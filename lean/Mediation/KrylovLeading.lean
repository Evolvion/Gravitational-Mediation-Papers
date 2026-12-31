import Mediation.KrylovMoments

/-! The leading contribution of the last cut. The estimate is valid at
zero vacuum probability and when any subdiagonal vanishes. -/

noncomputable section
namespace Mediation.Krylov
open Matrix Finset Filter
open scoped Matrix Topology
set_option maxHeartbeats 2300000

variable {n : ℕ} {δ e : ℝ} {T : Op n}
variable {E : Type*} [NormedAddCommGroup E] {D : Idx n → E}

def weightedMass (T : Op n) (δ : ℝ) (D : Idx n → E) : ℝ :=
  ∑ i, ‖D i‖ * weight T δ i.val

def scale (n : ℕ) (e : ℝ) : ℝ := Real.sqrt e ^ (n:ℝ)⁻¹

def leading (n : ℕ) (δ : ℝ) : ℝ :=
  ∑ i : Idx n, (coefficient n δ i.val * δ^(n-i.val)) ^ (n:ℝ)⁻¹

theorem weightedMass_nonneg (H : Form T δ) (D : Idx n → E) :
    0 ≤ weightedMass T δ D :=
  sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (weight_nonneg H _)

theorem scale_nonneg (n : ℕ) (e : ℝ) : 0 ≤ scale n e :=
  Real.rpow_nonneg (Real.sqrt_nonneg _) _

theorem scale_pow (hn : 0 < n) (e : ℝ) : scale n e ^ n = Real.sqrt e :=
  Real.rpow_inv_natCast_pow (Real.sqrt_nonneg _) hn.ne'

theorem leading_nonneg (n : ℕ) (hd : 0 ≤ δ) : 0 ≤ leading n δ :=
  sum_nonneg fun _ _ => Real.rpow_nonneg
    (mul_nonneg (coefficient_nonneg n hd _) (pow_nonneg hd _)) _

theorem leading_zero (hn : 0 < n) :
    leading n 0 = Real.sqrt n.factorial ^ (n:ℝ)⁻¹ := by
  unfold leading
  rw [sum_eq_single (Fin.last n)]
  · simp [coefficient,gain]
  · intro j _ hj
    have h : j.val ≠ n := fun e => hj (Fin.ext e)
    rw [zero_pow (show n-j.val ≠ 0 by omega),mul_zero,Real.zero_rpow (by positivity)]
  · simp

theorem leading_power (hn : 0 < n) : (leading n 0 ^ 2)^n = (n.factorial:ℝ) := by
  rw [leading_zero hn,← pow_mul,Nat.mul_comm,pow_mul,
    Real.rpow_inv_natCast_pow (Real.sqrt_nonneg _) hn.ne',Real.sq_sqrt (by positivity)]

variable {ι : Type*} {L : Filter ι} {d v : ι → ℝ}

theorem scale_zero (hn : 0 < n) (he : Tendsto v L (𝓝 0)) :
    Tendsto (fun i => scale n (v i)) L (𝓝 0) := by
  have hh := he.sqrt.rpow_const (Or.inr (by positivity : 0 ≤ (n:ℝ)⁻¹))
  rw [Real.sqrt_zero,Real.zero_rpow (by positivity)] at hh
  exact hh

theorem leading_limit (n : ℕ) (hd : Tendsto d L (𝓝 0)) :
    Tendsto (fun i => leading n (d i)) L (𝓝 (leading n 0)) := by
  unfold leading
  apply tendsto_finsetSum
  intro i _
  unfold coefficient gain
  exact (((hd.const_mul _).mul_const _).const_add _ |>.mul (hd.pow _)).rpow_const
    (Or.inr (by positivity))

theorem small_limit (n : ℕ) (hd : Tendsto d L (𝓝 0)) :
    ∀ᶠ i in L, smallRadius n (d i) := by
  have hh := (hd.const_mul ((n+1:ℝ)^n)).const_mul (n+1:ℝ)
  rw [mul_zero,mul_zero] at hh
  exact (hd.eventually_le_const zero_lt_one).and
    (hh.eventually_le_const (by norm_num : (0:ℝ) < 1/2))

variable [NormedSpace ℂ E]

theorem weighted_bound (hn : 0 < n) (H : Form T δ) (hδ : smallRadius n δ)
    (M : Moments T D e) (hD : ∀ i, ‖D i‖ ≤ 1) :
    weightedMass T δ D ≤ leading n δ * scale n e := by
  unfold weightedMass leading scale
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  have hd := radius H
  have hw := weight_nonneg H i.val
  have he : weight T δ i.val ^ n ≤ reach T i.val * δ^(n-i.val) := by
    conv_lhs => arg 2; rw [← Nat.add_sub_of_le (show i.val ≤ n by omega)]
    rw [pow_add]
    exact mul_le_mul (weight_pow H _) (pow_le_pow_left₀ hw (weight_le _ _ _) _)
      (by positivity) (reach_nonneg _ _)
  have he' : (‖D i‖ * weight T δ i.val)^n ≤
      coefficient n δ i.val * δ^(n-i.val) * Real.sqrt e := by
    rw [mul_pow]
    apply (mul_le_mul (pow_le_of_le_one (norm_nonneg _) (hD i) hn.ne') he
      (by positivity) (norm_nonneg _)).trans
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right (recover H hδ M i) (pow_nonneg hd _)).trans_eq
    ring
  have hu := Real.rpow_le_rpow (by positivity) he' (by positivity : 0 ≤ (n:ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) hn.ne',
    Real.mul_rpow (mul_nonneg (coefficient_nonneg n hd _) (pow_nonneg hd _))
      (Real.sqrt_nonneg _)] at hu
  exact hu

end Mediation.Krylov
