import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! Finite rational Jacobi sign certificate from the even chain in III.
The use of these two pivots for the operator requires the stated analytic
identification of the wavefront norm and the infinite compression argument. -/
namespace Mediation.Wavefront
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

def w (l : ℕ) : ℚ := if l = 0 then 0 else
    ((l:ℚ)+1)*(l+2)/(2*(2*l+1))

def lower : ℚ := 63617486527514/100000000000000
def upper : ℚ := 63617486527515/100000000000000
def diagonal (x : ℚ) (n : ℕ) := 2*(2*(n:ℚ)+1)*x - w (n+1) - w (n-1)
def pivot (x : ℚ) : ℕ → ℚ
  | 0 => diagonal x 0
  | j+1 => diagonal x (2*j+2) - (w (2*j+1))^2 / pivot x j

def correction (x : ℚ) (n : ℕ) :=
  (w (n+1))^2 / (2*(2*(n:ℚ)+5)*(x-1/2))

theorem lower_sign :
    (∀ i : Fin 9, 0 < pivot lower i.val) ∧ pivot lower 9 < 0 := by
  decide +kernel

theorem upper_sign :
    (∀ i : Fin 12, 0 < pivot upper i.val) ∧
    correction upper 24 < pivot upper 12 := by
  decide +kernel

theorem odd_start : 2*w 2 ≤ 3 := by decide +kernel

theorem jacobi_tail (n : ℝ) (hn : 2 ≤ n) :
    n*(n+1)/(2*n-1)+(n+2)*(n+3)/(2*n+3) ≤ 2*n+1 := by
  have ha : 0 < 2*n-1 := by linarith
  have hb : 0 < 2*n+3 := by linarith
  rw [div_add_div _ _ ha.ne' hb.ne', div_le_iff₀ (mul_pos ha hb)]
  have hs : 0 ≤ n-2 := by linarith
  linarith only [mul_nonneg hs (sq_nonneg (n-2)), sq_nonneg (n-2), hs]

theorem pivot_step (d a c x y : ℝ) (ha : 0 < a) :
    a*x^2+2*c*x*y+d*y^2 = a*(x+c/a*y)^2+(d-c^2/a)*y^2 := by
  field_simp
  ring

end Mediation.Wavefront
