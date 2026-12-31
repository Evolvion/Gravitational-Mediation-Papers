import Mediation.MatchedRing

/-! The covariance hypothesis in the matched problem implies the
entrywise scale estimate for calibrated, possibly unequal radii. -/

noncomputable section
namespace Mediation.RingProbe
open scoped Topology ComplexConjugate
open Filter Mediation.Field
set_option maxHeartbeats 2300000
variable {k l : ℕ} {ι : Type*} {L : Filter ι} {r p d x : ι → ℝ}
  {w : ι → ℂ} {r₀ : ℝ} {M : ι → Probe.Moments}

theorem factor_limit (hr : Tendsto r L (𝓝 r₀)) (j : Fin 4) :
    Tendsto (fun i => factor (r i) j) L (𝓝 (factor r₀ j)) := by
  fin_cases j <;> simp only [factor] <;> first | exact tendsto_const_nhds | exact hr.ofReal

theorem scale_regular (hr : Tendsto r L (𝓝 r₀)) (h : Regular k L x M (fun _ => 1)) :
    Regular k L x (fun i => scaleBob (r i) (M i)) (fun i => (r i:ℂ)^2) := by
  intro a b
  have hh := ((factor_limit hr a).mul (h a b)).mul (factor_limit hr b)
  rw [mul_zero,zero_mul] at hh
  apply hh.congr'
  filter_upwards with i
  rw [← scale_vacuum,scaleBob,scaleBob]
  ring

theorem regular_matched (hr : Tendsto r L (𝓝 r₀))
    (hw : ∀ i, ‖w i‖ ≤ p i) (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, 0 < x i)
    (hm : Tendsto (fun i => (p i + d i) / x i^k) L (𝓝 0)) :
    Regular k L x (fun i => moments (p i) (d i) (r i) (w i)) (fun i => (r i:ℂ)^2) := by
  apply scale_regular hr
  intro a b
  refine squeeze_zero_norm (a:=fun i => (p i + d i) / x i^k) ?_ hm
  intro i
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hx i)]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (hx i).le _)
  have hp := (norm_nonneg _).trans (hw i)
  have h := hd i
  fin_cases a <;> fin_cases b <;>
    simp [matched,vacuum,← Complex.ofReal_add,abs_of_nonneg hp,abs_of_nonneg (add_nonneg hp h)]
      <;> linarith only [hw i,h]

def measured (k l : ℕ) (p d r : ℝ) (w : ℂ) (x : ℝ) :=
  excess (output k l (moments p d r w) x) (-1)

/-- Measured excess from the two actual local decoder outputs, including
the channel penalty at the first nonzero nonlinear order. -/
theorem matched_limit (hkl : k ≤ l) (hr : Tendsto r L (𝓝 r₀))
    (hw : ∀ i, ‖w i‖ ≤ p i) (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, 0 < x i)
    (ht : Tendsto x L (𝓝 0)) (hm : Tendsto (fun i => (p i + d i) / x i^k) L (𝓝 0)) :
    Tendsto (fun i => (measured k l (p i) (d i) (r i) (w i) (x i) -
      x i*((p i+d i)*r i - p i*(1+(r i)^2)/2)) / x i^(k+2)) L
      (𝓝 (-(1 + if k=l then (r₀^2)^(k+2) else 0)/(2*(k+2).factorial))) := by
  have hh := signal hkl ht (fun i => (hx i).ne') (hr.ofReal.pow 2)
    (regular_matched hr hw hd hx hm)
  simp only [matched_drift,penalty,← Complex.ofReal_pow] at hh
  by_cases h : k=l
  · simpa only [measured,ite_eq_left h,Complex.div_ofNat_re,Complex.neg_re,Complex.add_re,
      Complex.one_re,Complex.ofReal_re,div_div] using hh
  · simpa only [measured,ite_eq_right h,Complex.div_ofNat_re,Complex.neg_re,Complex.add_re,
      Complex.one_re,Complex.zero_re,div_div] using hh

end Mediation.RingProbe
