import Mediation.BellDynamics

/-! Connect the kernel's integer computation to the real Taylor polynomial.
The factorial, the quarter-step denominator and every reset scale appear
explicitly. No numerical enclosure is imported from Python. -/

noncomputable section
namespace Mediation.Circuit
set_option maxHeartbeats 1700000

def castV (z : IV) : V := fun i => (z i : ℝ)

theorem drive_scale (z : IV) :
    castV (drive z) = (35964:ℝ) • A (castV z) := by
  ext i
  change ((drive z i : ℤ) : ℝ) = 35964 * (drive (castV z) i / 35964)
  fin_cases i <;> simp [drive, castV] <;> ring

theorem refund_scale (z : IV) :
    castV (refund z) = (29282:ℝ) • R (castV z) := by
  ext i
  change ((refund z i : ℤ) : ℝ) = 29282 * (refund (castV z) i / 29282)
  fin_cases i <;> simp [refund, castV] <;> ring

theorem power_scale (z : IV) (n : ℕ) :
    castV (power z n) = (35964:ℝ)^n • (A^n) (castV z) := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [power, drive_scale, ih, map_smul, smul_smul, pow_succ' A,
      mul_apply_eq_comp, pow_succ' (35964:ℝ)]

theorem poly_succ (z : IV) (n : ℕ) :
    castV (poly z (n+1)) =
    ((n+1 : ℝ)*35964) • castV (poly z n) + castV (power z (n+1)) := by
  ext i
  simp [poly,castV]

theorem poly_scale (z : IV) (n : ℕ) :
    castV (poly z n) = (scale n : ℝ) • taylor A (n+1) (castV z) := by
  induction n with
  | zero => simp [poly,scale,taylor]
  | succ n ih =>
    have hs : taylor A (n+1+1) = taylor A (n+1) +
        (((n+1).factorial : ℝ)⁻¹) • A^(n+1) := by
      unfold taylor
      rw [Finset.sum_range_succ]
    rw [poly_succ, ih, power_scale, hs,
      add_apply, smul_apply, smul_add, smul_smul, smul_smul]
    congr 1
    · congr 1
      simp only [scale, Nat.factorial_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      push_cast
      ring
    · have hfac : (0:ℝ) < (n+1).factorial := by positivity
      congr 1
      unfold scale
      rw [Nat.cast_mul, Nat.cast_pow]
      push_cast
      field_simp

theorem den_pos (j : ℕ) : 0 < denominator j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [denominator]
    unfold scale
    split <;> positivity

theorem integer_model (j : ℕ) :
    castV (numerator j) = (denominator j : ℝ) • rounds (taylor A 41) j := by
  induction j with
  | zero =>
    ext i
    fin_cases i <;> norm_num [castV,numerator,denominator,rounds,initial]
  | succ j ih =>
    rw [numerator, denominator, rounds]
    split
    · rw [refund_scale, poly_scale, ih, map_smul, map_smul, map_smul]
      push_cast
      simp only [smul_smul]
      congr 1
      ring
    · rw [poly_scale, ih, map_smul]
      push_cast
      simp only [smul_smul, mul_one]
      rw [mul_comm]

theorem interval {i : Fin 6} {n : ℕ} (h : encloses i n) :
    (n:ℝ)/10^15 ≤ rounds (taylor A 41) 13 i ∧
    rounds (taylor A 41) 13 i ≤ (n+1 : ℝ)/10^15 := by
  have hp : (0:ℝ) < denominator 13 := by exact_mod_cast den_pos 13
  have eq := congrFun (integer_model 13) i
  change (numerator 13 i : ℝ) = (denominator 13 : ℝ) * rounds (taylor A 41) 13 i at eq
  have lo : (n:ℝ) * denominator 13 ≤ 10^15 * (numerator 13 i : ℝ) := by
    exact_mod_cast h.1
  have hi : 10^15 * (numerator 13 i : ℝ) ≤ (n+1:ℝ) * denominator 13 := by
    exact_mod_cast h.2
  rw [eq] at lo hi
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith only [lo]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hi]

end Mediation.Circuit
