import Mediation.ScalarBuild

/-! The exact rational boost of the squared visibility used in the
scalar vertex test. The iteration can use a separate downward-rounded
unboosted value. The proved bound uses the rational upper value only. -/

namespace Mediation.Planes.ScalarTest
open Mediation.Cell (indices pop splineError)
set_option maxHeartbeats 2600000

def populationFactor (p r : ℕ) : ℚ := ((4*p^2*r^2:ℕ):ℚ)/((p^2+r^2)^2:ℕ)
def boostFactor (l k : ℚ) : ℚ := (l+k)^2/(4*l*k)
def visibilityUpper (Q V : ℕ) (l k : ℚ) := (V:ℚ)/Q * boostFactor l k
def squaredUpper (Q p r V : ℕ) (l k : ℚ) :=
  populationFactor p r * visibilityUpper Q V l k
def firstGuess (p r V : ℕ) := 4*p^2*r^2*V/(p^2+r^2)^2
def charge (z y : ℚ) := 3/8*((y-z)/z)^2

theorem charge_eq (z y : ℚ) : (charge z y:ℝ) = Cell.interactionError z y := by
  unfold charge Cell.interactionError
  push_cast
  rfl

theorem boostFactor_eq {l k : ℚ} (hl : 0 < l) (hk : 0 < k) :
    (boostFactor l k:ℝ) = (Cell.boost l k)^2 := by
  unfold boostFactor Cell.boost
  push_cast
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring

theorem visibility_upper {l k : ℚ} {u h : ℝ} {Q V : ℕ} (hl : 0 < l) (hk : 0 < k)
    (bound : Real.exp (-(2*u)*h) ≤ (V:ℝ)/Q) :
    (Cell.boost l k * Real.exp (-u*h))^2 ≤ (visibilityUpper Q V l k:ℝ) := by
  rw [visibilityUpper,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,
    boostFactor_eq hl hk,mul_pow,sq (Real.exp _),← Real.exp_add,
    show -u*h + -u*h = -(2*u)*h by ring,mul_comm (Cell.boost _ _ ^ 2)]
  exact mul_le_mul_of_nonneg_right bound (sq_nonneg _)

theorem visibility_le_one {l k : ℚ} {u h : ℝ} {Q V : ℕ} (hl : 0 < l) (hk : 0 < k)
    (bound : Real.exp (-(2*u)*h) ≤ (V:ℝ)/Q) (test : visibilityUpper Q V l k ≤ 1) :
    |Cell.boost l k * Real.exp (-u*h)| ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs,one_pow]
  exact (visibility_upper hl hk bound).trans (by exact_mod_cast test)

namespace Data

theorem Valid.populationFactor_eq {d : Data} (w : d.Valid) :
    (populationFactor d.p d.r:ℝ) = 4*pop d.q*(1-pop d.q) := by
  rw [populationFactor,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,
    w.right_eq,w.pop_eq,sumSq]
  push_cast
  have p := w.p
  field_simp

theorem Valid.squared_upper {d : Data} (w : d.Valid)
    {l k : ℚ} {u h : ℝ} {V : ℕ} (hl : 0 < l) (hk : 0 < k)
    (bound : Real.exp (-(2*u)*h) ≤ (V:ℝ)/d.Q) :
    coherenceSq d.q (Cell.boost l k * Real.exp (-u*h)) ≤
      (squaredUpper d.Q d.p d.r V l k:ℝ) := by
  rw [squaredUpper,Rat.cast_mul,w.populationFactor_eq,coherenceSq]
  exact mul_le_mul_of_nonneg_left (visibility_upper hl hk bound)
    (mul_nonneg (mul_nonneg (by norm_num) (Cell.pop_nonneg _)) (Cell.complement_pos _).le)

end Data

end Mediation.Planes.ScalarTest
