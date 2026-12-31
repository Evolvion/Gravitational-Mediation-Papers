import Mediation.Rayleigh

/-! The factorial factors in the real cosine and sine sectors. Index
l denotes a degree and m is the nonnegative azimuthal order. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

def fac (n : ℕ) : ℝ := n.factorial

theorem fac_pos (n : ℕ) : 0 < fac n := by
  unfold fac
  exact_mod_cast Nat.factorial_pos n

theorem fac_succ (n : ℕ) : fac (n+1) = ((n:ℝ)+1) * fac n := by
  simp [fac, Nat.factorial_succ]

theorem choose_quotient (i j : ℕ) :
    ((i+j).choose j : ℝ) = fac (i+j) / (fac i * fac j) := by
  rw [eq_div_iff (mul_pos (fac_pos i) (fac_pos j)).ne', ← mul_assoc]
  unfold fac
  exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j

def azimuth (l m : ℕ) : ℝ :=
  if m ≤ l then fac l / Real.sqrt (fac (l-m) * fac (l+m)) else 0

theorem azimuth_pos {l m : ℕ} (hm : m ≤ l) : 0 < azimuth l m := by
  rw [azimuth, ite_eq_left hm]
  exact div_pos (fac_pos _) (Real.sqrt_pos.mpr (mul_pos (fac_pos _) (fac_pos _)))

theorem azimuth_nonneg (l m : ℕ) : 0 ≤ azimuth l m := by
  by_cases h : m ≤ l
  · exact (azimuth_pos h).le
  · simp [azimuth,h]

theorem azimuth_sq {l m : ℕ} (hm : m ≤ l) :
    azimuth l m ^ 2 = fac l ^ 2 / (fac (l-m) * fac (l+m)) := by
  rw [azimuth, ite_eq_left hm, div_pow,
    Real.sq_sqrt (mul_pos (fac_pos _) (fac_pos _)).le]

@[simp] theorem axial_factor (l : ℕ) : azimuth l 0 = 1 := by
  simp [azimuth, Real.sqrt_mul_self (fac_pos l).le, (fac_pos l).ne']

theorem successor_factor {l m : ℕ} (h : m < l) :
    azimuth l (m+1)^2 * ((l:ℝ) + m + 1) = azimuth l m^2 * (l - (m:ℝ)) := by
  rw [azimuth_sq h, azimuth_sq h.le, show l+(m+1) = l+m+1 by omega, fac_succ,
    show l-m = l-(m+1)+1 by omega, fac_succ]
  push_cast [Nat.cast_sub (show m+1 ≤ l by omega)]
  have he : (l:ℝ) - ((m:ℝ)+1)+1 = (l:ℝ)-m := by ring
  rw [he]
  have hl : (m:ℝ) < l := by exact_mod_cast h
  have hpos := sub_pos.mpr hl
  have ha := fac_pos (l-(m+1))
  have hb := fac_pos (l+m)
  field_simp

theorem factor_decreases {l m : ℕ} (h : m < l) : azimuth l (m+1) < azimuth l m := by
  apply (sq_lt_sq₀ (azimuth_nonneg _ _) (azimuth_nonneg _ _)).mp
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (l:ℝ) + m + 1)
  rw [successor_factor h]
  exact mul_lt_mul_of_pos_left (by linarith [Nat.cast_nonneg (α := ℝ) m])
    (pow_pos (azimuth_pos h.le) _)

theorem factor_anti (l : ℕ) : Antitone (azimuth l) := by
  apply antitone_nat_of_succ_le
  intro m
  by_cases h : m < l
  · exact (factor_decreases h).le
  · rw [azimuth, ite_eq_right (by omega)]
    exact azimuth_nonneg _ _

theorem factor_le (l m : ℕ) : azimuth l m ≤ 1 :=
  (factor_anti l (Nat.zero_le m)).trans_eq (axial_factor l)

theorem nonaxial (l : ℕ) : azimuth l 1 < 1 := by
  cases l with
  | zero => norm_num [azimuth]
  | succ l => exact (factor_decreases (show 0 < l+1 by omega)).trans_eq (axial_factor _)

theorem dipole_factor {l : ℕ} (h : 0 < l) :
    azimuth l 1 ^ 2 = l / ((l:ℝ)+1) := by
  have hi := successor_factor h
  simp only [axial_factor, Nat.cast_zero, add_zero, one_pow, sub_zero, one_mul] at hi
  exact (eq_div_iff (by positivity)).mpr hi

theorem entry_pos (k : ℕ) {s : ℝ} (hs : 0 < s) (i j : ℕ) :
    0 < entry k s i j := by
  have hc : 0 < (j + (i+k)).choose (i+k) := Nat.choose_pos (by omega)
  have := weight_pos k i
  have := weight_pos k j
  unfold entry
  positivity

theorem reindexed (m : ℕ) {s : ℝ} (hs : 0 < s) (i j : ℕ) :
    entry (2*m) s i j = azimuth (i+m) m * azimuth (j+m) m * pascal s (i+m) (j+m) := by
  have h1 := azimuth_pos (show m ≤ i+m by omega)
  have h2 := azimuth_pos (show m ≤ j+m by omega)
  have h3 := pascal_pos hs (i+m) (j+m)
  have h4 := entry_pos (2*m) hs i j
  suffices hh : entry (2*m) s i j ^ 2 =
      (azimuth (i+m) m * azimuth (j+m) m * pascal s (i+m) (j+m)) ^ 2 by
    exact (sq_eq_sq₀ h4.le (by positivity)).mp hh
  rw [entry, div_pow, mul_pow, mul_pow, weight_sq, weight_sq,
    mul_pow, mul_pow, azimuth_sq (by omega), azimuth_sq (by omega), pascal,
    Nat.choose_symm_add (a := i+m) (b := j+m)]
  simp only [choose_quotient]
  simp only [Nat.add_sub_cancel,
    show i+m+m = i+2*m by omega, show j+m+m = j+2*m by omega,
    show i+2*m+1+j = (i+m)+(j+m)+1 by omega, show j+(i+2*m) = (i+m)+(j+m) by omega]
  have hi := fac_pos i
  have hj := fac_pos j
  have hm := fac_pos (2*m)
  have hmi := fac_pos (i+m)
  have hmj := fac_pos (j+m)
  have hi' := fac_pos (i+2*m)
  have hj' := fac_pos (j+2*m)
  field_simp

theorem angular_entries (m : ℕ) {s : ℝ} (hs : 2 < s) (i j : ℕ) :
    block (2*m) (radius hs) (e i) j =
      azimuth (i+m) m * azimuth (j+m) m * pascal s (i+m) (j+m) := by
  rw [entries (u := radius hs) _ (root_pos hs), inverse, reindexed m (by linarith)]

end Mediation.Harmonic
