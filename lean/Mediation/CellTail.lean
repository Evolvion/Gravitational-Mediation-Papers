import Mediation.CellFinite
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Explicit control of the Gaussian tail and of the neighboring
coefficients just outside the retained range. The endpoint inequality
is the one checked by the integer certificate in scaled coordinates. -/

noncomputable section
namespace Mediation.Cell
open MeasureTheory Real Set
set_option maxHeartbeats 1500000

def pad : ℝ := 1/10^13

theorem pad_pos : 0 < pad := by unfold pad; positivity

theorem exp_33 : 4 * exp (-33) ≤ pad := by
  have p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (by linarith only [Real.exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 33
  rw [← exp_nat_mul] at p
  norm_num at p
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  unfold pad
  linarith only [p]

theorem exp_36 : 74 * exp (-36) ≤ pad := by
  have p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (by linarith only [Real.exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 36
  rw [← exp_nat_mul] at p
  norm_num at p
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  unfold pad
  linarith only [p]

theorem tail_factor {y : ℝ} (hy : 36 ≤ y) : (2+2*y)*exp (-y) ≤ pad := by
  have p : 2+2*y ≤ 74*exp (y-36) := by
    linarith only [hy,Real.add_one_le_exp (y-36)]
  apply (mul_le_mul_of_nonneg_right p (exp_pos _).le).trans
  rw [mul_assoc,← exp_add,show y-36 + -y = -36 by ring]
  exact exp_36

theorem corrected_formula (d x : ℝ) :
    corrected d x = density d x*(1 + d*(1-2*(d*x^2))/3) := by
  unfold corrected secondD
  ring

theorem coefficient_small {d x : ℝ} (hd : 0 < d) (hu : d ≤ 1) (hx : 36 ≤ d*x^2) :
    |corrected d x| ≤ pad := by
  have p : √(d/π) ≤ 1 := Real.sqrt_le_one.mpr
    ((div_le_one pi_pos).mpr (by linarith only [hu,pi_gt_three]))
  have q : |1+d*(1-2*(d*x^2))/3| ≤ 2+2*(d*x^2) := by
    have e := mul_le_mul_of_nonneg_right hu (show 0 ≤ d*x^2 by positivity)
    have r := mul_nonneg hd.le (show 0 ≤ d*x^2 by positivity)
    exact abs_le.mpr ⟨by linarith only [e,hx,hd],by linarith only [r,hx,hu]⟩
  rw [corrected_formula,abs_mul,abs_of_nonneg (density_nonneg _ _),mul_comm]
  apply le_trans _ (tail_factor hx)
  apply mul_le_mul q _ (density_nonneg _ _) (by linarith only [hx])
  unfold density
  rw [neg_mul]
  exact mul_le_of_le_one_left (exp_pos _).le p

theorem tail_density {d x : ℝ} (hd : 0 < d) (hx : 36 ≤ d*x^2) :
    density d x ≤ pad * density (d/16) x := by
  have p : √(d/π) = 4*√(d/16/π) := by
    rw [show d/16/π=(d/π)/16 by ring,sqrt_div (x:=d/π) (by positivity) 16,
      show √(16:ℝ)=4 by rw [show (16:ℝ)=4^2 by norm_num,sqrt_sq (by norm_num)]]
    ring
  have q : exp (-d*x^2) ≤ exp (-33) * exp (-(d/16)*x^2) := by
    rw [← exp_add,exp_le_exp]
    linarith only [hx]
  unfold density
  rw [p]
  apply (mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 4*√(d/16/π))).trans
  rw [show 4*√(d/16/π)*(exp (-33)*exp (-(d/16)*x^2)) =
    (4*exp (-33))*(√(d/16/π)*exp (-(d/16)*x^2)) by ring]
  exact mul_le_mul_of_nonneg_right exp_33 (by positivity)

structure Cut (d : ℝ) (m : ℤ) : Prop where
  pos : 0 < d
  step : d ≤ 1
  size : 1 ≤ m
  edge : 144 ≤ (2*(m:ℝ)-1)^2*d

def indices (m : ℤ) := Finset.Ico (-m) m
def lowerKnot (m : ℤ) := -m-2
def upperKnot (m : ℤ) := m+1
def window (m : ℤ) := Ioc (knot (lowerKnot m)) (knot (upperKnot m))

variable {d x : ℝ} {m j : ℤ}

theorem Cut.order (h : Cut d m) : lowerKnot m ≤ upperKnot m := by
  have := h.size
  unfold lowerKnot upperKnot
  omega

theorem Cut.sides (h : Cut d m) :
    knot (lowerKnot m) ≤ -1 ∧ 1 ≤ knot (upperKnot m) := by
  have t : 1 ≤ (m:ℝ) := by exact_mod_cast h.size
  unfold lowerKnot upperKnot knot
  push_cast
  constructor <;> linarith only [t]

theorem Cut.far (h : Cut d m) (hx : (m:ℝ)-1/2 ≤ |x|) : 36 ≤ d*x^2 := by
  have p : 1 ≤ (m:ℝ) := by exact_mod_cast h.size
  have q := pow_le_pow_left₀ (by linarith only [p]) hx 2
  rw [sq_abs] at q
  linarith only [h.edge,mul_le_mul_of_nonneg_right q h.pos.le]

theorem Cut.ghost (h : Cut d m) (hj : j ∉ indices m) : |exactWeight d j| ≤ pad := by
  apply coefficient_small h.pos h.step
  apply h.far
  rw [indices,Finset.mem_Ico] at hj
  rcases le_or_gt m j with l|l
  · have a : (m:ℝ) ≤ j := by exact_mod_cast l
    unfold knot
    linarith only [a,le_abs_self ((j:ℝ)+1/2)]
  · have a : (j:ℝ) ≤ -(m:ℝ) := by exact_mod_cast (show j ≤ -m by omega)
    unfold knot
    linarith only [a,neg_le_abs ((j:ℝ)+1/2)]

theorem Cut.outside (h : Cut d m) (hx : x ∉ window m) :
    density d x ≤ pad*density (d/16) x := by
  apply tail_density h.pos
  apply h.far
  by_contra! p
  apply hx
  obtain ⟨p,q⟩ := abs_lt.mp p
  unfold window lowerKnot upperKnot knot
  rw [Set.mem_Ioc]
  push_cast
  constructor <;> linarith only [p,q]

end Mediation.Cell
