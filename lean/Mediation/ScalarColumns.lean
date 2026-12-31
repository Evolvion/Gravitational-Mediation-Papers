import Mediation.ScalarSignal

/-! Exact local column cost. Its two oscillatory terms carry the first
and second harmonics. No phase is discarded before summing the axes. -/

noncomputable section
namespace Mediation.Planes.ScalarTest
open scoped Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory Matrix Mediation.Field Mediation.Overlap
open Mediation.Twin Mediation.Ridge
open Mediation.Cell (site cubic indices pop splineError)
set_option maxHeartbeats 2400000

variable {ω h q v I : ℝ} {n m : ℤ} {F g : ℤ → ℝ}
variable {β : Type} [Fintype β]

def γ₂ (o : Orbit β) := ip (o.v 2) (o.v 0) * rot o.ω 1

theorem γ₂_bound (o : Orbit β) : ‖γ₂ o‖ ≤ 1 := by
  rw [γ₂,norm_mul,rot_unit,mul_one]
  exact ip_bound (o.unit _) (o.unit _)

theorem double_shift (o : Orbit β) (t : ℝ) :
    ip (o.v (t+1)) (o.v (t-1)) = ip (o.v 2) (o.v 0) := by
  have e := o.shift 2 0 (t-1)
  rwa [show 2+(t-1)=t+1 by ring,zero_add] at e

theorem double_phase (o : Orbit β) (w : ℂ) (t : ℝ) :
    o.phase w t * o.phase w (t-1) = w^2 * rot o.ω 1 * rot (-(2*o.ω)) t := by
  rw [Orbit.phase,Orbit.phase,mul_mul_mul_comm,← sq,mul_assoc]
  unfold rot
  rw [← Complex.exp_add,← Complex.exp_add]
  push_cast
  congr 2
  ring

theorem double_gram (o : Orbit β) (w : ℂ) (t : ℝ) :
    dp (o.forward w t) (o.backward w t) =
      (w^2*γ₂ o * rot (-(2*o.ω)) t).re := by
  rw [Orbit.forward,Orbit.backward,dp_complex,starRingEnd_self_apply]
  have e (x y : β → ℂ) (c : ℂ) : ip x (c • y) = c*ip x y := by
    rw [ip,ip,dotProduct_smul,smul_eq_mul]
  rw [e,double_shift,← mul_assoc,double_phase,γ₂]
  congr 1
  ring

theorem triple_cost (X Y Z : β → ℂ) (a b c : ℝ) :
    cost (a • X + b • Y + c • Z) =
      a^2*cost X + b^2*cost Y + c^2*cost Z +
      2*a*b*dp Y X + 2*a*c*dp Z X + 2*b*c*dp Y Z := by
  rw [cost_add,cost_add,cost_scale,cost_scale,cost_scale,dp_add,dp_scale,dp_scale,dp_scale,
    dp_symm _ X,dp_symm _ X,dp_symm _ Y,dp_scale,dp_scale,dp_scale,dp_symm Y Z]
  ring

def quadLeft (n : ℤ) (F g : ℤ → ℝ) (j : ℤ) := g j * edge n F g j ^ 2
def quadRight (n : ℤ) (F g : ℤ → ℝ) (j : ℤ) := g (j+n) * edge n F g j ^ 2

def crossLeft (o : Orbit β) (w : ℂ) (n : ℤ) (F g : ℤ → ℝ) (q σ : ℝ) (j : ℤ) :=
  z n F q j * edge n F g j * o.gram w (site n j σ)
def crossRight (o : Orbit β) (w : ℂ) (n : ℤ) (F g : ℤ → ℝ) (q σ : ℝ) (j : ℤ) :=
  z n F q (j+n) * edge n F g j * o.gram w (site n j σ)

theorem column_cost (o : Orbit β) (x : Axis) {j : ℤ} (hn : 0 < n) (hg : 0 < g j)
    (F : ℤ → ℝ) (q r σ : ℝ) :
    cost (column o x n F g q r j (site n j σ))/g j =
      x.z^2*(z n F q j ^ 2/g j) +
      r^2*‖x.w‖^2 * (quadLeft n F g j + quadRight n F g (j-n)) +
      r^2 * (O n F g j * (x.w^2*γ₂ o * rot (-(2*o.ω)) (site n j σ)).re) +
      2*r*x.z * (crossLeft o x.w n F g q σ j + crossRight o x.w n F g q σ (j-n)) := by
  rw [column,triple_cost,o.cost_v,o.cost_forward,o.cost_backward,o.forward_gram,o.backward_gram,
    double_gram,quadLeft,quadRight,crossLeft,crossRight,site_back hn,sub_add_cancel,O]
  field_simp
  ring

end Mediation.Planes.ScalarTest
