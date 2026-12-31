import Mediation.BellTools
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Paper II, section on the ordering of physical overlap thresholds.
A finite weighted sum stays below any uniform absolute bound when damped by
a common Gaussian phase of arbitrary nonnegative variance, including zero. -/

noncomputable section
namespace Mediation.Overlap
open ProbabilityTheory MeasureTheory Filter Finset
open scoped NNReal
set_option maxHeartbeats 3200000
variable {ι : Type*} [Fintype ι]

def rot (s x : ℝ) : ℂ := Complex.exp ((s:ℂ)*x*Complex.I)
def damping (v s : ℝ) : ℂ := Complex.exp (-(v:ℂ)*(s:ℂ)^2/2)

theorem mean (c : ℂ) (s : ℝ) (v : ℝ≥0) :
    (∫ x, c*rot s x ∂gaussianReal 0 v) = c*damping v s := by
  rw [integral_const_mul,rot_sum]
  where
    rot_sum : (∫ x, rot s x ∂gaussianReal 0 v) = damping v s := by
      unfold rot
      rw [← charFun_apply_real,charFun_gaussianReal,damping]
      simp [neg_div]

theorem finite_average (c : ι → ℂ) (s : ι → ℝ) {v L : ℝ} (hv : 0 ≤ v)
    (h : ∀ x : ℝ, |(∑ i, c i * rot (s i) x).re| ≤ L) :
    |(∑ i, c i * damping v (s i)).re| ≤ L := by
  let μ := gaussianReal 0 (⟨v,hv⟩ : ℝ≥0)
  let : IsProbabilityMeasure μ := instIsProbabilityMeasureGaussianReal _ _
  have hi (i : ι) : Integrable (fun x => c i * rot (s i) x) μ := by
    refine Integrable.of_bound (by unfold rot; fun_prop) ‖c i‖ (Eventually.of_forall ?_)
    intro x
    rw [norm_mul,rot,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  have hs : Integrable (fun x => ∑ i, c i * rot (s i) x) μ :=
    integrable_finsetSum _ (fun i _ => hi i)
  have he : (∫ x, (∑ i, c i * rot (s i) x).re ∂μ) = (∑ i, c i * damping v (s i)).re := by
    change (∫ x, RCLike.re (∑ i, c i * rot (s i) x) ∂μ) = _
    rw [integral_re hs,integral_finsetSum _ (fun i _ => hi i)]
    have he (i : ι) : (∫ x, c i * rot (s i) x ∂μ) = c i * damping v (s i) :=
      mean (c i) (s i) ⟨v,hv⟩
    simp_rw [he]
    rfl
  rw [← he]
  apply abs_integral_le_integral_abs.trans
  have ha : Integrable (fun x => |(∑ i, c i * rot (s i) x).re|) μ := hs.re.abs
  exact (integral_mono ha (integrable_const L) h).trans_eq (by simp [Measure.real])

theorem rescale (C k x y r s : ℝ) (hk : k ≠ 0) :
    Bell.factor C k x y r s =
      damping C (k*x-k*r+(y-s)) * damping (C*(1/k^2-1)) (k*x-k*r) *
        rot 1 (k*x*y-k*r*s) := by
  unfold Bell.factor damping rot
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  field_simp
  ring

end Mediation.Overlap
