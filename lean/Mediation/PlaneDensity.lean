import Mediation.PlaneKernel

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Gaussian normalization, characteristic function and a bounded
continuous multiplication rule, with the density from CellScore. -/

open Mediation.Cell (density)
variable {h : ℝ}

def varianceOf (h : ℝ) : ℝ≥0 := (1/(2*h)).toNNReal

theorem var_eq (hh : 0 < h) : (varianceOf h:ℝ) = 1/(2*h) :=
  Real.coe_toNNReal _ (by positivity)

theorem var_ne (hh : 0 < h) : varianceOf h ≠ 0 := by
  rw [← NNReal.coe_ne_zero,var_eq hh]
  positivity

theorem pdf_eq (hh : 0 < h) : density h = gaussianPDFReal 0 (varianceOf h) := by
  funext t
  rw [density,gaussianPDFReal,var_eq hh,sub_zero,← Real.sqrt_inv,
    show (2*π*(1/(2*h)))⁻¹ = h/π by field_simp,
    show -(t^2)/(2*(1/(2*h))) = -h*t^2 by field_simp]

theorem f_pos (hh : 0 < h) (t : ℝ) : 0 < density h t := by
  rw [pdf_eq hh]
  exact gaussianPDFReal_pos _ _ _ (var_ne hh)

theorem f_cont (h : ℝ) : Continuous (density h) := by unfold density; fun_prop

theorem f_int (hh : 0 < h) : Integrable (density h) volume := by
  rw [pdf_eq hh]
  exact integrable_gaussianPDFReal _ _

theorem f_total (hh : 0 < h) : (∫ t, density h t) = 1 := by
  rw [pdf_eq hh]
  exact integral_gaussianPDFReal_eq_one _ (var_ne hh)

theorem f_char (hh : 0 < h) (c : ℂ) (d : ℝ) :
    (∫ t : ℝ, (density h t:ℂ) * (c*rot d t)) = c*damping (1/(2*h)) d := by
  have he := mean c d (varianceOf h)
  rw [integral_gaussianReal_eq_integral_smul (var_ne hh),var_eq hh] at he
  simpa only [Complex.real_smul,pdf_eq hh] using he

theorem f_char_int (hh : 0 < h) (c : ℂ) (d : ℝ) :
    Integrable (fun t => (density h t:ℂ) * (c*rot d t)) volume := by
  apply ((f_int hh).mul_const ‖c‖).mono' (by have := f_cont h; unfold rot; fun_prop)
  apply Filter.Eventually.of_forall
  intro t
  rw [norm_mul,norm_mul,rot_unit,mul_one,Complex.norm_of_nonneg (f_pos hh t).le]

theorem times_bound {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Continuous g)
    {r : ℝ} (h : ∀ t, |g t| ≤ r) : Integrable (fun t => f t*g t) volume := by
  apply (hf.norm.mul_const r).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro t
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (g t)]
  exact mul_le_mul_of_nonneg_left (h t) (norm_nonneg _)

theorem f_times (hh : 0 < h) {g : ℝ → ℝ} (hg : Continuous g)
    {r : ℝ} (hb : ∀ t, |g t| ≤ r) : Integrable (fun t => density h t * g t) volume :=
  times_bound (f_int hh) hg hb

theorem f_char_norm (hh : 0 < h) {ω : ℝ} (hw : 2*h ≤ ω) :
    ‖damping (1/(2*h)) (-ω)‖ ≤ exp (-h) := by
  have hd : damping (1/(2*h)) (-ω) = (exp (-(1/(2*h))*(-ω)^2/2):ℂ) := by
    rw [damping,Complex.ofReal_exp]
    push_cast
    rfl
  rw [hd,Complex.norm_of_nonneg (exp_pos _).le,exp_le_exp]
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ ω+2*h by linarith)]

end Mediation.Planes
