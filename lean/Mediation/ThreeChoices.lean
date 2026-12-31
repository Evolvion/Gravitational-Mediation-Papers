import Mediation.ProbeDecoder

/-! Paper III, finite-strength Gaussian detection. Starting from the four
ordered moments and the Gaussian branch formula, compute the output of the
actual decoder, including both resets. A positive gap guarantees a positive,
unit-trace, nonseparable output for an explicit interval of squared couplings. -/

noncomputable section
namespace Mediation.Probe
open scoped ComplexConjugate ComplexOrder Matrix
open Finset Matrix Mediation.Field
set_option maxHeartbeats 4400000

def test (Y : Sq Label) (u : ℂ) :=
  (u*Y d 0 + conj u*Y 0 d - Y a a - Y b b - Y p p - Y q q)/2

theorem decoded {Y : Sq Label} (h : Y.IsHermitian) (u : ℂ) :
    excess (decode Y) (conj u) = (test Y u).re := by
  have he : (u * Y d 0).re = (conj u * Y 0 d).re := by
    have hc : conj (Y d 0) = Y 0 d := h.apply _ _
    conv_lhs => rw [← Complex.conj_re (u*Y d 0),map_mul,hc]
  unfold test
  rw [Complex.div_ofNat_re]
  simp only [Complex.sub_re,Complex.add_re,he]
  simp [excess,decode,branch_entry,flag,mask,address,source,a,b,d,p,q]
  rw [show (0 : Label) = (0,0) by rfl]
  ring

theorem pulled_back (X : Sq Label) (u : ℂ) :
    test (rotate X) u = ∑ e, weight u e * X e.1 e.2 := by
  simp only [test,rotate_entry,neg_zero,mul_div_assoc',mul_sum,← sub_div,← add_div,
    ← sum_add_distrib,← sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro e _
  unfold weight
  ring

theorem centered (u : ℂ) : ∑ e, weight u e = 0 := by
  have h := coefficient u 0 0
  simpa (config := {decide := true}) [coeff,delta,atom] using h

theorem response_eq {M : Moments} (h : (covariance M).PosSemidef)
    {x : ℝ} (hx : 0 ≤ x) (u : ℂ) :
    excess (output M x) (conj u) = Detector.response off (weight u) (exponent M) x := by
  rw [output,decoded (rotate_positive (state_positive h hx)).isHermitian,pulled_back]
  have hc := decompose (fun e => weight u e * (Complex.exp (↑x * exponent M e) - 1))
  simp only [diagonal_zero,mul_zero,Complex.exp_zero,sub_self,sum_const_zero,add_zero] at hc
  rw [Detector.response,← sum_div,← Complex.re_sum,hc]
  simp only [state,of_apply,Prod.mk.eta,mul_sub,mul_one,sum_sub_distrib,centered,sub_zero,
    mul_div_assoc',← sum_div,Complex.div_ofNat_re]

theorem finite_error {M : Moments} (h : (covariance M).PosSemidef) {u : ℂ} (ha : Aligned M u)
    {x Z : ℝ} (hx : 0 ≤ x) (hz : ∀ e ∈ off, ‖exponent M e‖ ≤ Z) :
    |excess (output M x) (conj u) - x*gap M| ≤ Real.sqrt 2 / 3 * x^2 * Z^2 := by
  rw [response_eq h hx,← slope_eq ha]
  exact Detector.error off (weight u) (exponent M) hx count (squared_cost ha.unit).le
    (fun e _ => left_half h e) hz

/-- Only the moment conditions, gap and coupling remain as inputs. Neither a
response slope nor Fourier weights nor output positivity are assumptions. -/
theorem entangled {M : Moments} (h : (covariance M).PosSemidef) (hab : M 2 0 = M 0 2)
    (hd : 0 < gap M) {x Z : ℝ} (hx : 0 < x)
    (hz : ∀ e ∈ off, ‖exponent M e‖ ≤ Z) (hs : 2*Real.sqrt 2*x*Z^2 ≤ 3*gap M) :
    (output M x).PosSemidef ∧ (output M x).trace = 1 ∧ ¬ Separable (output M x) ∧
    ∃ φ : ℂ, ‖φ‖ = 1 ∧ 0 < x*gap M/2 ∧ x*gap M/2 ≤ excess (output M x) φ := by
  obtain ⟨u,ha⟩ := align h hab
  have hn : ‖conj u‖ = 1 := by rw [RCLike.norm_conj,ha.unit]
  have he := Detector.detection off (weight u) (exponent M) hx count (squared_cost ha.unit).le
    (fun e _ => left_half h e) hz (slope_eq ha) hd hs
  rw [← response_eq h hx.le] at he
  obtain ⟨hp,ht⟩ := output_state h hx.le
  exact ⟨hp, ht, fun sep => (no_excess sep hn).not_gt (he.1.trans_le he.2), conj u,hn,he⟩

end Mediation.Probe
