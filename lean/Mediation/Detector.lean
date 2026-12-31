import Mediation.Remainder

noncomputable section
namespace Mediation.Detector
open Mediation.Remainder
set_option maxHeartbeats 1300000

/-- Each of the three cosine phases occurs three times among the nine
diagonal entries of the decoder-adjoint witness. -/
theorem diagonal_cost (c s : ℝ) (h : c^2+s^2=1) :
    3*(((c-2)/9)^2+(((-c+Real.sqrt 3*s)/2-2)/9)^2+
          (((-c-Real.sqrt 3*s)/2-2)/9)^2)=1/2 := by
  have he := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  linarith only [h,congrArg (fun x : ℝ => s^2*x) he]

variable {ι : Type*}

def response (F : Finset ι) (w z : ι → ℂ) (b : ℝ) :=
  ∑ i ∈ F, (w i * (Complex.exp (↑b*z i)-1)).re / 9

def slope (F : Finset ι) (w z : ι → ℂ) :=
  ∑ i ∈ F, (w i*z i).re / 9

theorem scalar_error (w z : ℂ) {b Z : ℝ} (hb : 0 ≤ b) (hz : z.re ≤ 0) (hn : ‖z‖ ≤ Z) :
    |(w*(Complex.exp (↑b*z)-1)).re/9-b*((w*z).re/9)| ≤ ‖w‖*(b^2*Z^2/18) := by
  have hr : (↑b*z : ℂ).re ≤ 0 := by
    simpa [Complex.mul_re] using mul_nonpos_of_nonneg_of_nonpos hb hz
  have he : (w*(Complex.exp (↑b*z)-1)).re/9-b*((w*z).re/9) =
      (w*(Complex.exp (↑b*z)-1-↑b*z)).re/9 := by
    rw [mul_sub w (Complex.exp (↑b*z)-1) (↑b*z),Complex.sub_re,show w*(↑b*z)=(↑b:ℂ)*(w*z) by ring]
    simp [Complex.mul_re]
    ring
  rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ)<9)]
  have hs := exp_quadratic hr
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb,mul_pow] at hs
  have hh := Complex.abs_re_le_norm (w*(Complex.exp (↑b*z)-1-↑b*z))
  rw [norm_mul] at hh
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hn 2) (sq_nonneg b)
  linarith only [hh,mul_le_mul_of_nonneg_left hs (norm_nonneg w),
    mul_le_mul_of_nonneg_left ht (norm_nonneg w)]

theorem error (F : Finset ι) (w z : ι → ℂ) {b Z : ℝ} (hb : 0 ≤ b)
    (hc : F.card=72) (hw : ∑ i ∈ F, ‖w i‖^2 ≤ 1)
    (hz : ∀ i ∈ F, (z i).re ≤ 0) (hn : ∀ i ∈ F, ‖z i‖ ≤ Z) :
    |response F w z b-b*slope F w z| ≤ (Real.sqrt 2/3)*b^2*Z^2 := by
  have hsum : ∑ i ∈ F, ‖w i‖ ≤ 6*Real.sqrt 2 := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq F (fun i => ‖w i‖) (fun _ => (1:ℝ))
    simp [hc] at hh
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    linarith only [hh,hw]
  rw [response,slope,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ F).trans
  apply (Finset.sum_le_sum (s:=F) (fun i hi => scalar_error (w i) (z i) hb
    (hz i hi) (hn i hi))).trans
  rw [← Finset.sum_mul]
  linarith only [mul_le_mul_of_nonneg_right hsum (show 0 ≤ b^2*Z^2 by positivity)]

theorem detection (F : Finset ι) (w z : ι → ℂ) {b Z d : ℝ} (hb : 0 < b)
    (hc : F.card=72) (hw : ∑ i ∈ F, ‖w i‖^2 ≤ 1)
    (hz : ∀ i ∈ F, (z i).re ≤ 0) (hn : ∀ i ∈ F, ‖z i‖ ≤ Z)
    (he : slope F w z=d) (hd : 0 < d) (hs : 2*Real.sqrt 2*b*Z^2 ≤ 3*d) :
    0 < b*d/2 ∧ b*d/2 ≤ response F w z b := by
  have h := (abs_le.mp (error F w z hb.le hc hw hz hn)).1
  rw [he] at h
  exact ⟨by positivity,by linarith only [h,mul_le_mul_of_nonneg_left hs hb.le]⟩

end Mediation.Detector
