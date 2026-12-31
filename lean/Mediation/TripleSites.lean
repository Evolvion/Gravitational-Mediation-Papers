import Mediation.TripleGram

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Gauge phases for two adjacent edges. The outer-column
correlation retains exactly one oscillatory factor at frequency 2ω. -/

variable {β : Type} [Fintype β]
open Mediation.Cell (site cubic indices pop splineError PairTest)

structure Normalized (W : Columns β) (g₁ g₂ : ℝ) : Prop where
  l : cost W.l = 1
  m : cost W.m = 1
  r : cost W.r = 1
  lm : ‖ip W.l W.m‖ = g₁
  mr : ‖ip W.m W.r‖ = g₁
  lr : ‖ip W.l W.r‖ = g₂

namespace Orbit
variable (o : Orbit β)

def second := ip (o.v 2) (o.v 0)
def beat (w : ℂ) := w^2 * rot o.ω 1 * o.second

def sites (w : ℂ) (t : ℝ) : Columns β :=
  ⟨o.backward w t,o.v t,o.forward w t⟩

theorem beat_norm {w : ℂ} (hw : ‖w‖ = 1) : ‖o.beat w‖ = ‖o.second‖ := by
  rw [beat,norm_mul,norm_mul,norm_pow,hw,one_pow,rot_unit,one_mul,one_mul]

theorem beat_phase (w : ℂ) (t : ℝ) :
    o.phase w t * o.phase w (t-1) = w^2 * rot o.ω 1 * rot (-(2*o.ω)) t := by
  have he : rot (-o.ω) t * rot (-o.ω) (t-1) = rot o.ω 1 * rot (-(2*o.ω)) t := by
    unfold rot
    rw [← Complex.exp_add,← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [phase,phase,mul_mul_mul_comm,he,sq,mul_assoc (w*w)]

theorem sites_l (w : ℂ) (t : ℝ) :
    ip (o.sites w t).m (o.sites w t).l = o.phase w (t-1) * o.γ := by
  have he := o.γ_shift (t-1)
  rw [sub_add_cancel] at he
  simp only [sites,backward]
  rw [ip,dotProduct_smul,smul_eq_mul,← ip,he]

theorem sites_r (w : ℂ) (t : ℝ) :
    ip (o.sites w t).r (o.sites w t).m = o.phase w t * o.γ := by
  simp only [sites,forward]
  rw [ip,star_smul,Complex.star_def,starRingEnd_self_apply,smul_dotProduct,smul_eq_mul,← ip,o.γ_shift]

theorem sites_outer (w : ℂ) (t : ℝ) :
    ip (o.sites w t).r (o.sites w t).l = o.beat w * rot (-(2*o.ω)) t := by
  have he := o.shift 2 0 (t-1)
  rw [show 2+(t-1)=t+1 by ring,zero_add] at he
  simp only [sites,forward,backward]
  rw [ip,star_smul,Complex.star_def,starRingEnd_self_apply,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,← ip,he,← mul_assoc,o.beat_phase,beat,second]
  ring

theorem outer_re (w : ℂ) (t : ℝ) :
    dp (o.sites w t).l (o.sites w t).r = (o.beat w * rot (-(2*o.ω)) t).re := by
  rw [dp_symm,dp,o.sites_outer]

theorem sites_norm {w : ℂ} (hw : ‖w‖ = 1) (t : ℝ) :
    Normalized (o.sites w t) ‖o.γ‖ ‖o.second‖ := by
  constructor
  · simp only [sites,o.cost_backward,hw,one_pow]
  · exact o.cost_v _
  · simp only [sites,o.cost_forward,hw,one_pow]
  · rw [ip_swap,o.sites_l,Complex.norm_conj,norm_mul,o.phase_norm,hw,one_mul]
  · rw [ip_swap,o.sites_r,Complex.norm_conj,norm_mul,o.phase_norm,hw,one_mul]
  · rw [ip_swap,o.sites_outer,Complex.norm_conj,norm_mul,o.beat_norm hw,rot_unit,mul_one]

theorem sites_diag {w : ℂ} (hw : ‖w‖ = 1) (B : Sq β) (z : β → ℂ) :
    dp (w • z) (B *ᵥ w • z) = dp z (B *ᵥ z) := by
  rw [dp_complex,Matrix.mulVec_smul,ip,dotProduct_smul,smul_eq_mul,← mul_assoc,
    ← Complex.normSq_eq_conj_mul_self,← Complex.sq_norm,hw,one_pow,Complex.ofReal_one,one_mul,dp,ip]

theorem sites_edge_l (w : ℂ) (t : ℝ) (B : Sq β) :
    form B (o.sites w t).m (o.sites w t).l =
      o.phase w (t-1)*form B (o.v ((t-1)+1)) (o.v (t-1)) := by
  simp only [sites,backward,form,ip,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul,sub_add_cancel]

theorem sites_edge_r (w : ℂ) (t : ℝ) (B : Sq β) :
    form B (o.sites w t).r (o.sites w t).m =
      o.phase w t*form B (o.v (t+1)) (o.v t) := by
  simp only [sites,forward,form,ip,star_smul,Complex.star_def,starRingEnd_self_apply,
    smul_dotProduct,smul_eq_mul]

end Orbit

end Mediation.Planes
