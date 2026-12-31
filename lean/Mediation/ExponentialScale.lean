import Mediation.Remainder

/-! Scale-sensitive exponential remainders for Paper III. The error
caused by a perturbation of an exponent carries an extra factor of the
perturbation, needed at the small signals from larger fixed rings. -/

noncomputable section
namespace Mediation.RingProbe
open scoped Topology
open Filter Finset
set_option maxHeartbeats 1500000

theorem exp_difference (a b : ℂ) :
    ‖Complex.exp (a+b) - Complex.exp a - b‖ ≤
      Real.exp ‖a‖ * (‖b‖^2 * Real.exp ‖b‖) + ‖a‖ * Real.exp ‖a‖ * ‖b‖ := by
  have ha : ‖Complex.exp a - 1‖ ≤ ‖a‖ * Real.exp ‖a‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp a 1
  have hb : ‖Complex.exp b - 1 - b‖ ≤ ‖b‖^2 * Real.exp ‖b‖ := by
    rw [sub_sub]
    simpa [sum_range_succ] using Complex.norm_exp_sub_sum_le_norm_mul_exp b 2
  rw [Complex.exp_add,show Complex.exp a * Complex.exp b - Complex.exp a - b =
    Complex.exp a * (Complex.exp b - 1 - b) + (Complex.exp a - 1)*b by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul (Complex.norm_exp_le_exp_norm _) hb (norm_nonneg _)
    (Real.exp_pos _).le) (mul_le_mul_of_nonneg_right ha (norm_nonneg _))

theorem exp_scaled (k : ℕ) {x : ℂ} (hx : x ≠ 0) (z d : ℂ) :
    ‖(Complex.exp (x * (z+d)) - Complex.exp (x*z) - x*d) / x^(k+2)‖ ≤
    ‖d / x^k‖ * Real.exp ‖x*z‖ * (‖d‖ * Real.exp ‖x*d‖ + ‖z‖) := by
  rw [mul_add,norm_div,norm_div,norm_pow,norm_pow]
  apply (div_le_div_of_nonneg_right (exp_difference _ _) (by positivity)).trans_eq
  have hn := norm_ne_zero_iff.mpr hx
  simp only [norm_mul,pow_add]
  field_simp

variable {ι : Type*} {L : Filter ι} {x z d : ι → ℂ} {u : ℂ}

theorem difference_limit {k : ℕ} (hx : Tendsto x L (𝓝 0)) (hn : ∀ i, x i ≠ 0)
    (hz : Tendsto z L (𝓝 u)) (hd : Tendsto (fun i => d i / x i^k) L (𝓝 0)) :
    Tendsto (fun i => (Complex.exp (x i * (z i + d i)) - Complex.exp (x i * z i) -
      x i * d i) / x i^(k+2)) L (𝓝 0) := by
  have hd' : Tendsto d L (𝓝 0) := by
    have hh := hd.mul (hx.pow k)
    simpa only [zero_mul,div_mul_cancel₀ _ (pow_ne_zero _ (hn _))] using hh
  apply squeeze_zero_norm (fun i => exp_scaled k (hn i) (z i) (d i))
  have he := (hd.norm.mul (hx.mul hz).norm.rexp).mul
    ((hd'.norm.mul (hx.mul hd').norm.rexp).add hz.norm)
  simpa only [norm_zero,zero_mul] using he

theorem tail_limit (m : ℕ) (hx : Tendsto x L (𝓝 0)) (hn : ∀ i, x i ≠ 0)
    (hz : Tendsto z L (𝓝 u)) :
    Tendsto (fun i => (Complex.exp (x i * z i) -
      ∑ j ∈ range (m+1), (x i * z i)^j / (j.factorial:ℂ)) / x i^m) L (𝓝 0) := by
  refine squeeze_zero_norm (a:=fun i => ‖x i‖ * ‖z i‖^(m+1) * Real.exp ‖x i * z i‖) ?_ ?_
  · intro i
    rw [norm_div,norm_pow]
    apply (div_le_div_of_nonneg_right
      (Complex.norm_exp_sub_sum_le_norm_mul_exp _ (m+1)) (by positivity)).trans_eq
    have hp := norm_ne_zero_iff.mpr (hn i)
    rw [norm_mul,mul_pow,pow_succ ‖x i‖]
    field_simp
  · have hh := (hx.norm.mul (hz.norm.pow (m+1))).mul (hx.mul hz).norm.rexp
    simpa only [norm_zero,zero_mul] using hh

end Mediation.RingProbe
