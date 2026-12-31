import Mediation.OffsetSpectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A complex exponential has a global quadratic tangent error with
constant one half. Linear interpolation cancels the tangent, giving
the one-eighth coefficient uniformly on the whole frequency cell. -/

noncomputable section
namespace Mediation.Planes.Offset
open MeasureTheory Set
set_option maxHeartbeats 3200000

theorem unit_tangent (t : ℝ) : ‖unit t - 1 - axis t‖ ≤ t^2/2 := by
  let f (x : ℝ) := Complex.exp (axis t * x) - 1 - axis t * x
  let g (x : ℝ) := (Complex.exp (axis t * x)-1) * axis t
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    have hx : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := by
      simpa using (hasDerivAt_id' x).ofReal_comp
    have he := hx.const_mul (axis t)
    have hh := (he.cexp.sub_const 1).sub he
    rw [mul_one,← sub_one_mul] at hh
    exact hh
  have he : (∫ x in (0:ℝ)..1, g x) = unit t - 1 - axis t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((show Continuous g by unfold g; fun_prop).intervalIntegrable _ _)]
    simp [f,unit]
  rw [← he,show t^2/2 = ∫ x in (0:ℝ)..1, t^2*x by
    rw [intervalIntegral.integral_const_mul,integral_id]; ring]
  apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
    ((show Continuous (fun x : ℝ => t^2*x) by fun_prop).intervalIntegrable _ _)
  apply Filter.Eventually.of_forall
  intro x hx
  have hh : axis t * x = Complex.I * ((t*x:ℝ):ℂ) := by
    rw [axis,Complex.ofReal_mul]
    ring
  unfold g
  rw [hh,norm_mul]
  apply (mul_le_mul_of_nonneg_right Real.norm_exp_I_mul_ofReal_sub_one_le
    (norm_nonneg _)).trans_eq
  rw [axis,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg hx.1.le,
    mul_right_comm,← sq,Real.norm_eq_abs,sq_abs]

theorem local_tangent (x y : ℝ) :
    ‖unit y - unit x - unit x * axis (y-x)‖ ≤ (y-x)^2/2 := by
  have he : unit y = unit x * unit (y-x) := by rw [← unit_add,add_sub_cancel]
  rw [he,← mul_sub_one,← mul_sub,norm_mul,unit_norm,one_mul]
  exact unit_tangent _

theorem unit_chord (a b t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ‖((1-t:ℝ):ℂ)*unit a + (t:ℂ)*unit b - unit ((1-t)*a+t*b)‖ ≤ (b-a)^2/8 := by
  let x := (1-t)*a+t*b
  have he : ((1-t:ℝ):ℂ)*unit a + (t:ℂ)*unit b - unit x =
      ((1-t:ℝ):ℂ)*(unit a - unit x - unit x * axis (a-x)) +
        (t:ℂ)*(unit b - unit x - unit x * axis (b-x)) := by
    have hz : ((1-t:ℝ):ℂ)*axis (a-x) + (t:ℂ)*axis (b-x) = 0 := by
      unfold axis x
      push_cast
      ring
    push_cast at hz ⊢
    linear_combination unit x * hz
  change ‖_ - unit x‖ ≤ _
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ht,
    Real.norm_of_nonneg (sub_nonneg.mpr hu)]
  apply (add_le_add (mul_le_mul_of_nonneg_left (local_tangent _ _) (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left (local_tangent _ _) ht)).trans
  unfold x
  linarith only [sq_nonneg ((2*t-1)*(b-a))]

end Mediation.Planes.Offset
