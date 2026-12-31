import Mediation.OffsetSpectrum

/-! The exact rational recurrence used by the endpoint evaluator is the
Taylor polynomial of the unit complex phase. A geometric majorant
controls every omitted term on the closed interval up to two radians. -/

noncomputable section
namespace Mediation.Planes.Offset
open Finset
set_option maxHeartbeats 2600000

def fromRat (a b : ℚ) : ℂ := a + b*Complex.I

theorem taylor_step (y a b : ℚ) (k : ℕ) :
    fromRat (-y*b/((k:ℚ)+1)) (y*a/((k:ℚ)+1)) =
      fromRat a b * axis (y:ℝ) / ((k:ℂ)+1) := by
  unfold fromRat axis
  push_cast
  field_simp
  linear_combination - (y:ℂ)*(b:ℂ)*Complex.I_sq

theorem taylor_eq (y : ℚ) (k : ℕ) :
    fromRat (taylor y k).re (taylor y k).im =
        ∑ i ∈ range k, axis (y:ℝ) ^ i / (i.factorial:ℂ) ∧
    fromRat (taylor y k).nextRe (taylor y k).nextIm =
        axis (y:ℝ) ^ k / (k.factorial:ℂ) := by
  induction k with
  | zero => simp [taylor,fromRat]
  | succ k ih =>
    rw [taylor]
    dsimp only
    constructor
    · rw [sum_range_succ,← ih.1,← ih.2]
      unfold fromRat
      push_cast
      ring
    · rw [taylor_step,ih.2,Nat.factorial_succ,pow_succ]
      push_cast
      rw [div_mul_eq_mul_div,div_div, mul_comm (k.factorial:ℂ)]

theorem term_tail {z : ℂ} (hz : ‖z‖ ≤ 2) (k : ℕ) :
    ‖z^(k+40) / ((k+40).factorial:ℂ)‖ ≤
      (1/2:ℝ)^k * (2^40 / ((40:ℕ).factorial:ℝ)) := by
  rw [norm_div,norm_pow,Complex.norm_natCast]
  induction k with
  | zero =>
    rw [pow_zero,one_mul,Nat.zero_add]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity)
  | succ k ih =>
    rw [show k+1+40 = (k+40)+1 by omega,Nat.factorial_succ,pow_succ ‖z‖ (k+40),pow_succ (1/2:ℝ) k,Nat.cast_mul]
    rw [mul_comm _ (((k+40).factorial:ℕ):ℝ),mul_div_mul_comm,mul_right_comm _ (1/2:ℝ)]
    apply mul_le_mul ih _ (by positivity) (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)]
    push_cast
    linarith

theorem taylor_error {y : ℚ} (hl : 0 ≤ y) (hu : y ≤ 2) :
    ‖fromRat (taylor y 40).re (taylor y 40).im - unit y‖ ≤ 1/(10:ℝ)^24 := by
  have hn : ‖axis (y:ℝ)‖ ≤ 2 := by
    rw [axis,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact_mod_cast show |y| ≤ 2 by rw [abs_of_nonneg hl]; exact hu
  rw [(taylor_eq y 40).1,norm_sub_rev,unit,Complex.exp_eq_exp_ℂ]
  have hs := (hasSum_nat_add_iff' 40).mpr (NormedSpace.expSeries_div_hasSum_exp (axis (y:ℝ)))
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right ((2:ℝ)^40/((40:ℕ).factorial:ℝ))
  apply (hs.norm_le_of_bounded hg (term_tail hn)).trans
  norm_num [Nat.factorial]

end Mediation.Planes.Offset
