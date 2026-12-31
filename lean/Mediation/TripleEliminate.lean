import Mediation.TripleIntegration

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge
/-! Absorb the mixed term, then the remaining second harmonic, by
the two strictly positive squares tested by the matrix certificate. -/

variable {β : Type} [Fintype β]
open Mediation.Cell (site cubic indices pop splineError PairTest)

theorem first_square {B C : ℝ} (hb : 0 < B) (hc : 0 < C) (η D s c g : ℝ) :
    2*|s*c| * D*g - c^2*B ≤ s^2*((η-(η-D^2/(C*B)))*C*g^2) := by
  rw [sub_sub_cancel]
  have hi := sq_nonneg (|c| *B-|s| *D*g)
  rw [sub_sq,mul_pow,mul_pow,mul_pow,sq_abs,sq_abs] at hi
  rw [abs_mul]
  field_simp
  linarith only [hi]

theorem second_square {A C τ O : ℝ} (hc : 0 < C) (ht : 0 < τ)
    (hb : O^2 ≤ 4*A*C*τ) (g : ℝ) :
    g*O - τ*C*g^2 ≤ A := by
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4*C*τ)).mp
  linear_combination hb + sq_nonneg (O-2*C*τ*g)

namespace MatrixTest
variable {ω H q v I e η : ℝ} {n m : ℤ} {F : ℤ → ℝ} {b : ℤ → Triple}
    (h : MatrixTest ω H n m F b q v I e η)
include h

theorem mixed (s c g : ℝ) :
    2*|s*c| * D n b q e*g - c^2*B n b q e η ≤
    s^2*((η-τ n b q e η)*C₁ n b q*g^2) :=
  first_square h.gap h.c₁ η _ _ _ _

theorem eliminate {s c ν : ℝ} (ht : s^2+c^2=1) (hw : ω ≤ ν) (g₁ g₂ : ℝ) :
    3*tail n m F b + fixed n b q e η s c g₁ g₂ +
      s^2*(g₂*‖spectrum n (centers n) (O b q e) (2*ν)‖) ≤ 2*Cell.margin H n I := by
  have ha := second_square h.c₂ h.loss (h.bound ν hw) g₂
  have hl := mul_le_of_le_one_left h.level.le (show s^2 ≤ 1 by linarith only [ht,sq_nonneg c])
  rw [fixed,Cell.margin]
  unfold A at hl ha
  linear_combination h.mixed s c g₁ + s^2*ha + hl

theorem average (o : Orbit β) (hw : ω ≤ o.ω) (M : Responses β) {x y : Axis}
    (f : Frame x y) (hf : ∀ t, f.reply o M (Cell.pop q) (1-Cell.pop q) (√e) t ≤ 3/2)
    (hc : Continuous (f.reply o M (Cell.pop q) (1-Cell.pop q) (√e))) :
    Cell.common n m F (f.reply o M (Cell.pop q) (1-Cell.pop q) (√e)) ≤
      Cell.margin H n I := by
  have hi := integrate_wave hc (h.pointwise o M f hf)
  rw [o.beat_norm f.unit] at hi
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp
    (hi.trans (h.eliminate f.tilt hw _ _))

end MatrixTest
end Mediation.Planes
