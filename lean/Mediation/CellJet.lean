import Mediation.CellIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Gaussian derivatives for the cubic quasi-interpolant. Coordinates are
scaled by n, so that d = h/n² and the knot spacing is one. An explicit
polynomial majorant for the fourth derivative has integral at most 21d²
on every finite interval containing zero. -/

noncomputable section
namespace Mediation.Cell
open MeasureTheory Real
set_option maxHeartbeats 1500000

def firstD (d x : ℝ) := -2*d*x*density d x
def secondD (d x : ℝ) := (4*d^2*x^2-2*d)*density d x
def thirdD (d x : ℝ) := (-8*d^3*x^3+12*d^2*x)*density d x
def fourthD (d x : ℝ) := (16*d^4*x^4-48*d^3*x^2+12*d^2)*density d x

theorem density_cont (d : ℝ) : Continuous (density d) := by unfold density; fun_prop

theorem density_nonneg (d x : ℝ) : 0 ≤ density d x := by unfold density; positivity

theorem density_deriv (d x : ℝ) : HasDerivAt (density d) (firstD d x) x := by
  convert (((hasDerivAt_pow 2 x).const_mul (-d)).exp.const_mul (√(d/π))) using 1
  · rfl
  unfold firstD density
  norm_num
  ring

theorem first_deriv (d x : ℝ) : HasDerivAt (firstD d) (secondD d x) x := by
  convert ((hasDerivAt_id' x).const_mul (-2*d)).mul (density_deriv d x) using 1
  · rfl
  unfold firstD secondD
  ring

theorem second_deriv (d x : ℝ) : HasDerivAt (secondD d) (thirdD d x) x := by
  convert (((hasDerivAt_pow 2 x).const_mul (4*d^2)).sub_const (2*d)).mul
    (density_deriv d x) using 1
  · rfl
  unfold thirdD firstD
  norm_num
  ring

theorem third_deriv (d x : ℝ) : HasDerivAt (thirdD d) (fourthD d x) x := by
  convert (((hasDerivAt_pow 3 x).const_mul (-8*d^3)).add
    ((hasDerivAt_id' x).const_mul (12*d^2))).mul (density_deriv d x) using 1
  · rfl
  unfold fourthD firstD
  norm_num
  ring

def major (d x : ℝ) := (16*d^4*x^4-6*d^3*x^2+12*d^2)*density d x
def flux (d x : ℝ) := (-8*d^3*x^3-9*d^2*x)*density d x

theorem major_cont (d : ℝ) : Continuous (major d) := by unfold major density; fun_prop

theorem fourth_major {d : ℝ} (hd : 0 < d) (x : ℝ) : |fourthD d x| ≤ major d x := by
  unfold fourthD major
  rw [abs_mul,abs_of_nonneg (density_nonneg _ _)]
  apply mul_le_mul_of_nonneg_right _ (density_nonneg _ _)
  apply abs_le.mpr
  constructor
  · linarith only [sq_nonneg (32*d^2*x^2-27*d),sq_nonneg d]
  · linarith only [show 0 ≤ d^3*x^2 by positivity]

theorem major_nonneg {d : ℝ} (hd : 0 < d) (x : ℝ) : 0 ≤ major d x :=
  (abs_nonneg _).trans (fourth_major hd x)

theorem flux_deriv (d x : ℝ) :
    HasDerivAt (flux d) (major d x - 21*d^2*density d x) x := by
  convert (((hasDerivAt_pow 3 x).const_mul (-8*d^3)).sub
    ((hasDerivAt_id' x).const_mul (9*d^2))).mul (density_deriv d x) using 1
  · rfl
  unfold major firstD
  norm_num
  ring

theorem major_integral {d a b : ℝ} (hd : 0 < d) (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∫ x in a..b, major d x) ≤ 21*d^2 := by
  have i := (major_cont d).intervalIntegrable a b (μ:=volume)
  have j := ((density_cont d).const_mul (21*d^2)).intervalIntegrable a b (μ:=volume)
  have e : (∫ x in a..b, major d x - 21*d^2*density d x) = flux d b - flux d a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => flux_deriv d x) (i.sub j)
  rw [intervalIntegral.integral_sub i j,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (f:=density d) (ha.trans hb)] at e
  have l := setIntegral_le_integral (s:=Set.Ioc a b) (density_int hd)
    (Filter.Eventually.of_forall (density_nonneg d))
  rw [density_one hd] at l
  have p : 0 ≤ flux d a := by
    unfold flux
    apply mul_nonneg _ (density_nonneg _ _)
    rw [show -8*d^3*a^3-9*d^2*a = 8*d^3*(-a)^3+9*d^2*(-a) by ring]
    have := neg_nonneg.mpr ha
    positivity
  have q : flux d b ≤ 0 := by
    unfold flux
    apply mul_nonpos_of_nonpos_of_nonneg _ (density_nonneg _ _)
    rw [show -8*d^3*b^3-9*d^2*b = -(8*d^3*b^3+9*d^2*b) by ring]
    exact neg_nonpos.mpr (by positivity)
  linarith only [e,p,q,mul_le_mul_of_nonneg_left l (sq_nonneg d)]

end Mediation.Cell
