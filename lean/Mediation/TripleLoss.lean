import Mediation.TripleDefect

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Sharp penalties for the longitudinal column defect. -/

variable {β : Type} [Fintype β]
open Mediation.Cell (site cubic indices pop splineError PairTest)

namespace Triple

namespace Active
variable {b : Triple} {q : ℝ} (h : b.Active q)
include h

omit h in
theorem center_right (E : Columns β) :
    b.det q*size E.r^2 + b.s q*b.c*size E.m^2 ≤ b.s q*b.energy q E := by
  rw [b.left_complete,size_sq,size_sq]
  exact add_le_add_left (le_add_of_nonneg_left (cost_nonneg _)) _

omit h in
theorem center_left (E : Columns β) :
    b.det q*size E.l^2 + b.t q*b.c*size E.m^2 ≤ b.t q*b.energy q E := by
  rw [b.right_complete,size_sq,size_sq]
  exact add_le_add_left (le_add_of_nonneg_left (cost_nonneg _)) _

theorem outside (E : Columns β) :
    b.s q*size E.l^2+b.t q*size E.r^2-2*b.d*size E.l*size E.r ≤ b.energy q E := by
  rw [b.energy_eq,size_sq,size_sq]
  linarith only [mul_nonneg h.c_nn (cost_nonneg E.m),
    mul_le_mul_of_nonneg_left (size_dp E.l E.r) h.d]

variable {W : Columns β} {g₁ g₂ : ℝ} (u : Normalized W g₁ g₂)
include u

theorem penalty₂ {B : Sq β} (hb : B.IsHermitian) (s : ℝ) :
    s^2*b.C₂ q*g₂^2 ≤ b.energy q (b.residual q W B s)/b.α := by
  have he := gap_sq hb u.l u.r s (-s) b.α
  rw [u.lr,← b.residual_l,← b.residual_r] at he
  exact outside_penalty h.ap h.sp h.tp h.d h.det (h.outside _) he

theorem penalty₁ {B : Sq β} (hb : B.IsHermitian) (s : ℝ) :
    s^2*b.C₁ q*g₁^2 ≤ b.energy q (b.residual q W B s)/b.α := by
  rcases h.c_nn.eq_or_lt with hc|hc
  · rw [C₁,← hc,zero_mul,zero_mul,div_zero,mul_zero,zero_mul]
    exact div_nonneg (h.positive _) h.ap.le
  by_cases hz : 0 ≤ b.z q
  · have he := gap_sq hb u.m u.r (s*(b.z q/b.c)) (-s) b.α
    rw [u.mr,← b.residual_m q W B s,← b.residual_r q W B s,add_comm (size _),
      show s*(b.z q/b.c)- -s = s*(b.c+b.z q)/b.c by field_simp; ring] at he
    rw [C₁,abs_of_nonneg hz,ite_eq_left hz]
    exact adjacent_penalty h.ap h.sp hc h.det (center_right _) he
  have he := gap_sq hb u.l u.m s (s*(b.z q/b.c)) b.α
  rw [u.lm,← b.residual_l q W B s,← b.residual_m q W B s,
    show s-s*(b.z q/b.c) = s*(b.c+ -b.z q)/b.c by field_simp; ring] at he
  rw [C₁,abs_of_neg (not_le.mp hz),ite_eq_right hz]
  exact adjacent_penalty h.ap h.tp hc h.det (center_left _) he

theorem penalty {B : Sq β} (hb : B.IsHermitian) (s : ℝ) {η τ : ℝ}
    (ht : 0 ≤ τ) (he : τ ≤ η) :
    s^2*((η-τ)*b.C₁ q*g₁^2+τ*b.C₂ q*g₂^2) ≤
      η*(b.energy q (b.residual q W B s)/b.α) := by
  linarith only [mul_le_mul_of_nonneg_left (h.penalty₁ u hb s) (sub_nonneg.mpr he),
    mul_le_mul_of_nonneg_left (h.penalty₂ u hb s) ht]

end Active
end Triple

end Mediation.Planes
