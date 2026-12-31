import Mediation.BandNodes

/-! A common downward approximation to the exponential on [−1,0].
The thirty-two-term Taylor remainder and both rounding errors are
paid for before any powered Gaussian or visibility is used. -/

noncomputable section
namespace Mediation.Band
open Mediation.Cell Mediation.Planes
open Real

variable {x : ℚ}

theorem Ppos : 0 < (P:ℝ) := by norm_num [P]

theorem Qpos : 0 < (Q:ℝ) := by norm_num [Q]

theorem cast_floor {s : ℚ} (hs : 0 ≤ s) :
    (⌊s⌋₊:ℝ) ≤ s ∧ (s:ℝ) < (⌊s⌋₊:ℝ)+1 := by
  constructor
  · exact_mod_cast Nat.floor_le hs
  · exact_mod_cast Nat.lt_floor_add_one s

theorem cast_taylor (x : ℚ) (n : ℕ) :
    (taylor x n:ℝ) = ∑ j ∈ Finset.range n, (-(x:ℝ))^j/j.factorial := by
  induction n with
  | zero => simp [taylor]
  | succ n ih =>
    rw [taylor, Finset.sum_range_succ]
    push_cast
    rw [ih]

theorem exp_control (hl : 0 ≤ x) (hu : x ≤ 1) :
    |exp (-(x:ℝ)) - taylor x 32| ≤ 1/(P:ℝ) := by
  have hh : |-(x:ℝ)| ≤ 1 := by
    rw [abs_neg,abs_of_nonneg (Rat.cast_nonneg.mpr hl)]
    exact_mod_cast hu
  rw [cast_taylor]
  apply le_trans (Real.exp_bound hh (show 0 < 32 by decide))
  apply le_trans (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (abs_nonneg _) hh))
  norm_num [P,Nat.factorial]

def fraction (a : ℕ) := (a:ℝ)/P

theorem seed_bounds (hl : 0 ≤ x) (hu : x ≤ 1) :
    fraction (seed x) ≤ exp (-(x:ℝ)) ∧ exp (-(x:ℝ)) ≤ fraction (seed x) + 3/P := by
  have h := abs_le.mp (exp_control hl hu)
  have hx : (x:ℝ) ≤ 1 := by exact_mod_cast hu
  have hy : 1/3 ≤ exp (-(x:ℝ)) := by
    apply le_trans _ (exp_le_exp.mpr (neg_le_neg hx))
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) (by linarith only [Real.exp_one_lt_d9])
  have ht : 0 ≤ taylor x 32 := by
    apply (Rat.cast_nonneg (K := ℝ)).mp
    unfold P at h
    norm_num at h
    linarith only [h,hy]
  have hs := cast_floor (mul_nonneg ht (Nat.cast_nonneg (α := ℚ) P))
  rw [Rat.cast_mul,Rat.cast_natCast] at hs
  have hf : 1 ≤ ⌊taylor x 32 * P⌋₊ := by
    apply Nat.le_floor
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    unfold P at *
    norm_num at *
    linarith only [h,hy]
  unfold fraction seed
  rw [Nat.cast_sub hf,Nat.cast_one]
  have := Ppos
  rw [← neg_div,div_le_iff₀ this,le_div_iff₀ this] at h
  constructor
  · rw [div_le_iff₀ this]
    linarith only [hs,h]
  · rw [← add_div,le_div_iff₀ this]
    linarith only [hs,h]

end Mediation.Band
