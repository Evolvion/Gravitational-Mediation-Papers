import Mediation.PlaneInterference

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Split the edge between its two endpoints. The backward
contribution has the same expectation by Hermiticity. -/

variable {β : Type} [Fintype β]
open Mediation.Cell (density)

namespace Orbit
variable (o : Orbit β) (m : Mixture)

def forward (w : ℂ) (t : ℝ) := conj (o.phase w t) • o.v (t+1)
def backward (w : ℂ) (t : ℝ) := o.phase w (t-1) • o.v (t-1)
def transverse (w : ℂ) (t : ℝ) :=
  m.left t • o.forward w t + m.right t • o.backward w t
def combined (x : Axis) (r t : ℝ) :=
  (x.z*m.z t) • o.v t + r • o.transverse m x.w t

theorem cost_v (t : ℝ) : cost (o.v t) = 1 := by rw [cost,dp,o.unit,Complex.one_re]

theorem cost_forward (w : ℂ) (t : ℝ) : cost (o.forward w t) = ‖w‖^2 := by
  rw [forward,cost_complex,o.cost_v,Complex.norm_conj,o.phase_norm,mul_one]

theorem cost_backward (w : ℂ) (t : ℝ) : cost (o.backward w t) = ‖w‖^2 := by
  rw [backward,cost_complex,o.cost_v,o.phase_norm,mul_one]

theorem cost_transverse (w : ℂ) (t : ℝ) :
    cost (o.transverse m w t) ≤ m.g t ^ 2 * ‖w‖^2 := by
  have hh := cost_nonneg (o.forward w t - o.backward w t)
  rw [cost_sub,o.cost_forward,o.cost_backward] at hh
  rw [transverse,cost_add,cost_scale,cost_scale,o.cost_forward,o.cost_backward,dp_scale,
    dp_symm _ (o.forward w t),dp_scale,dp_symm _ (o.backward w t),Mixture.g]
  linarith only [mul_nonneg (mul_nonneg (m.lp t) (m.rp t)) hh]

theorem forward_gram (w : ℂ) (t : ℝ) :
    dp (o.forward w t) (o.v t) = o.gram w t := by
  rw [forward,dp_complex,starRingEnd_self_apply,o.γ_shift,gram]

theorem backward_gram (w : ℂ) (t : ℝ) :
    dp (o.backward w t) (o.v t) = o.gram w (t-1) := by
  have he := o.γ_shift (t-1)
  rw [sub_add_cancel] at he
  rw [backward,dp_complex,ip_swap,he,← map_mul,Complex.conj_re,gram]

theorem forward_bell (w : ℂ) (t : ℝ) (B : Sq β) :
    dp (o.forward w t) (B *ᵥ o.v t) = o.edgeB B w t := by
  rw [forward,dp_complex,starRingEnd_self_apply]
  rfl

theorem backward_bell (w : ℂ) (t : ℝ) {B : Sq β} (hb : B.IsHermitian) :
    dp (o.backward w t) (B *ᵥ o.v t) = o.edgeB B w (t-1) := by
  rw [backward,dp_complex,← form,form_swap hb,← map_mul,Complex.conj_re,edgeB,sub_add_cancel]

theorem transverse_gram (w : ℂ) (t : ℝ) :
    m.z t * dp (o.transverse m w t) (o.v t) = o.interference m w t * m.g t := by
  rw [transverse,dp_add,dp_scale,dp_scale,o.forward_gram,o.backward_gram,interference]
  have he := m.cross_id t
  unfold Mixture.cross Mixture.g at he
  unfold Mixture.z Mixture.g
  linear_combination (o.gram w t - o.gram w (t-1))*he

def estimate (x : Axis) (r t : ℝ) :=
  x.z^2*(m.g t-m.R*m.w t) + r^2*‖x.w‖^2*m.g t + 2*r*x.z*o.interference m x.w t

theorem cost_combined (x : Axis) (r t : ℝ) :
    cost (o.combined m x r t) / m.g t ≤ o.estimate m x r t := by
  rw [div_le_iff₀ (m.gp _),combined,cost_add,cost_scale,cost_scale,o.cost_v,dp_scale,
    dp_symm _ (o.v t),dp_scale,estimate]
  linear_combination x.z^2*m.z_sq t + r^2*o.cost_transverse m x.w t +
    (2*r*x.z)*o.transverse_gram m x.w t

theorem step [DecidableEq β] {B : Sq β} (hb : Binary B) (x : Axis) (r s t : ℝ) :
    2*s*dp (o.combined m x r t) (B *ᵥ o.v t) ≤ o.estimate m x r t + s^2*m.g t :=
  (scaled_step (m.gp t) ((contract hb _).trans_eq (o.cost_v _)) s).trans
    (add_le_add_left (o.cost_combined m x r t) _)

end Orbit

end Mediation.Planes
