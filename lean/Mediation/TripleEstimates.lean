import Mediation.TripleEnergy

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Bounds at one active triple, in the same normalization as
the integer certificate. -/

variable {β : Type} [Fintype β]
open Mediation.Cell (site cubic indices pop splineError PairTest)

namespace Triple

namespace Active
variable {b : Triple} {q : ℝ} (h : b.Active q)
include h


variable {W : Columns β} {g₁ g₂ : ℝ} (u : Normalized W g₁ g₂)
include u

theorem main_term {e : ℝ} (he : 0 ≤ e) :
    b.α*b.energy q W + (b.energy q (b.Zcol q W) + b.energy q (b.Xcol q (√e) W))/b.α =
      b.base q e + b.O q e*dp W.l W.r := by
  rw [W_energy u,h.Z_energy u,h.X_energy u,Real.sq_sqrt he,base,O]
  ring

theorem lowerZ : b.Z q ≤ b.energy q (b.Zcol q W)/b.α := by
  rw [h.Z_energy u,Z]
  apply div_le_div_of_nonneg_right _ h.ap.le
  linarith only [mul_le_of_le_one_right h.d (abs_le.mp u.outer).2]

theorem upperY {e : ℝ} (he : 0 ≤ e) :
    b.energy q (b.Ycol q (√e) W)/b.α ≤ b.Y q e := by
  rw [h.Y_energy u,Real.sq_sqrt he,Y]
  apply div_le_div_of_nonneg_right _ h.ap.le
  apply mul_le_mul_of_nonneg_left _ he
  have hp := mul_nonneg (mul_nonneg h.c_nn h.v_left_pos) h.v_right_pos
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp u.outer).1 hp]

theorem upperD (e : ℝ) :
    |b.metric q (b.Zcol q W) (b.Ycol q (√e) W)/b.α| ≤ b.D q e*g₁ := by
  rw [h.mixed,abs_div,abs_of_pos h.ap,abs_mul,abs_of_nonneg (sqrt_nonneg _),D]
  have hh := abs_sub ((b.x+(b.z q-b.c)*b.v₁ q)*(ip W.l W.m).im)
    ((b.y-(b.z q+b.c)*b.v₂ q)*(ip W.m W.r).im)
  rw [abs_mul,abs_mul] at hh
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hh.trans
    (add_le_add (mul_le_mul_of_nonneg_left u.lm_bound (abs_nonneg _))
      (mul_le_mul_of_nonneg_left u.mr_bound (abs_nonneg _)))) (sqrt_nonneg _)) h.ap.le).trans_eq
  ring

theorem upper_cross (e s c : ℝ) :
    2*s*c*(b.metric q (b.Zcol q W) (b.Ycol q (√e) W)/b.α) ≤ 2*|s*c| * b.D q e*g₁ := by
  apply (le_abs_self _).trans
  rw [abs_mul,mul_assoc 2,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc (2*|s*c|)]
  exact mul_le_mul_of_nonneg_left (h.upperD u e) (by positivity)

end Active
end Triple

end Mediation.Planes
