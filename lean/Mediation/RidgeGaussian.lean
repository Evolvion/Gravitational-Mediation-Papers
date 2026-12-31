import Mediation.RidgeQuadratic

/-! Restore the probability density and recover the exact scalar path
law. In the dimensionless variable t, the common Gaussian has variance
1/(2h), and the physical momentum entering every branch is Kt. -/

noncomputable section
namespace Mediation.Ridge
open scoped Matrix ComplexOrder ComplexConjugate Topology
open Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000

open Real Filter MeasureTheory ProbabilityTheory
open scoped NNReal

def variance : ℝ≥0 := ⟨1/(2*h),by norm_num [h]⟩
theorem variance_eq : (variance:ℝ) = 1/(2*h) := rfl
def μ := gaussianReal 0 variance

instance prob_μ : IsProbabilityMeasure μ := instIsProbabilityMeasureGaussianReal _ _

def line (r : Run) (K D : ℝ) (e : Entry r) (t : ℝ) :=
  (r.input e.1 e.2 * (damping D (dx r e) * rot 1 (action r e)) * witness r e) *
    rot (K*(dx r e + dy r e)) t
def conditional (r : Run) (K D t : ℝ) := (∑ e : Entry r, line r K D e t).re

theorem restore {f : ℝ → ℝ} (hf : 0 < ∫ t, g t * f t) : 0 < ∫ t, f t ∂μ := by
  have hv : variance ≠ 0 := by rw [← NNReal.coe_ne_zero]; norm_num [variance_eq,h]
  have he (t : ℝ) :
      gaussianPDFReal 0 variance t • f t = (√(2*π*(variance:ℝ)))⁻¹ * (g t * f t) := by
    rw [gaussianPDFReal,smul_eq_mul,mul_assoc,g,sub_zero]
    rw [show -(t^2)/(2*(variance:ℝ)) = -h*t^2 by norm_num [variance_eq,h]; ring]
  unfold μ
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp_rw [he]
  rw [integral_const_mul]
  have hv' : (0:ℝ) < variance := by norm_num [variance_eq,h]
  exact mul_pos (by positivity) hf

theorem line_int (r : Run) (K D : ℝ) (e : Entry r) : Integrable (line r K D e) μ := by
  unfold line
  apply Integrable.of_bound (by unfold rot; fun_prop)
    ‖r.input e.1 e.2 * (damping D (dx r e) * rot 1 (action r e)) * witness r e‖
  exact Eventually.of_forall fun _ => by rw [norm_mul,rot_unit,mul_one]

theorem damping_rescaled {K C : ℝ} (hk : K^2 = 2*C*h) (s : ℝ) :
    damping variance (K*s) = damping C s := by
  have h₀ : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by norm_num [h])
  have he : (K:ℂ)^2 = 2*C*h := by exact_mod_cast hk
  unfold damping
  rw [variance_eq]
  push_cast
  rw [mul_pow,he]
  congr 1
  field_simp

theorem condition_mean {K C : ℝ} (hk : K^2 = 2*C*h) (D : ℝ) (r : Run) :
    (∫ t, conditional r K D t ∂μ) = score r C D := by
  have hi : Integrable (fun t => ∑ e, line r K D e t) μ :=
    integrable_finsetSum _ (fun e _ => line_int r K D e)
  change (∫ t, RCLike.re (∑ e, line r K D e t) ∂μ) = _
  rw [integral_re hi,integral_finsetSum _ (fun e _ => line_int r K D e)]
  apply congrArg Complex.re
  apply Finset.sum_congr rfl
  intro e _
  unfold line μ
  rw [mean,damping_rescaled hk]
  unfold term
  ring

theorem raw_from_gaussian {K C D : ℝ} {r : Run} (hk : K^2 = 2*C*h)
    (hw : 0 < ∫ t, g t * (conditional r K D t/2-1)) : 2 < score r C D := by
  have hi : Integrable (fun t => ∑ e, line r K D e t) μ :=
    integrable_finsetSum _ (fun e _ => line_int r K D e)
  have hc : Integrable (conditional r K D) μ := hi.re
  have hh := restore hw
  rw [integral_sub (hc.div_const 2) (integrable_const 1),integral_div,
    condition_mean hk,integral_const] at hh
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hh
  linarith only [hh]

end Mediation.Ridge
