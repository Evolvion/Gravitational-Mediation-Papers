import Mediation.OffsetEndpoint
import Mediation.OffsetInterpolation
import Mediation.OffsetTail

/-! A certified bound on every real frequency in a closed interval,
including an interval that straddles the endpoint evaluation cutoff. -/

noncomputable section
namespace Mediation.Planes.Offset
open Finset
set_option maxHeartbeats 2600000

variable {Q : ℕ} {lo hi n : ℤ} {A : ℤ → ℝ} {X : ℤ → ℤ}
  {w δ : ℚ} {ν : ℝ}

theorem chord_scaled (hQ : Q ≤ 10^24) (hp : 0 < Q) (hn : 0 < n)
    (v : List ℤ) (hlen : 8*v.length ≤ Q) (hw : 0 < w) (hd : 0 < δ)
    (hu : w+δ ≤ 2*n) (hl : (w:ℝ) ≤ ν) (hr : ν ≤ ((w+δ:ℚ):ℝ)) :
    ‖series v (unit (-ν/n))‖ / Q ≤
      max (endpoint Q n (table v) w : ℝ) (endpoint Q n (table v) (w+δ) : ℝ) +
      (δ:ℝ)^2*moment v/(8*Q*n^2) := by
  rw [Rat.cast_add] at hr
  have he := frequency_chord v n w (by exact_mod_cast hd) hl hr
  apply (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (Q:ℝ))).trans
  rw [add_div,← max_div_div_right (by positivity : 0 ≤ (Q:ℝ))]
  apply add_le_add
  · rw [← Rat.cast_add]
    exact max_le_max (endpoint_sound hQ hp hn v hlen hw.le (by linarith))
      (endpoint_sound hQ hp hn v hlen (by positivity) hu)
  · apply le_of_eq
    rw [div_pow,div_mul_eq_mul_div,div_div,div_div]
    congr 1
    ring

theorem chord_sound (hQ : Q ≤ 10^24) (hp : 0 < Q) (hn : 0 < n)
    (h : Rounded Q lo hi A X) (hlen : 8*(sample lo hi X).length ≤ Q)
    (hw : 0 < w) (hd : 0 < δ) (hu : w+δ ≤ 2*n)
    (hl : (w:ℝ) ≤ ν) (hr : ν ≤ ((w+δ:ℚ):ℝ)) :
    ‖spectrum n (Ico lo hi) A ν‖ ≤ (chord Q n (table (sample lo hi X)) w δ : ℝ) := by
  apply (spectrum_rounded h n ν).trans
  rw [add_div,chord]
  push_cast
  apply add_le_add_left
  apply le_trans _ (chord_scaled hQ hp hn _ hlen hw hd hu hl hr)
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) (attenuation_le _)) (by positivity)

theorem bound_sound (hQ : Q ≤ 10^24) (hp : 0 < Q) (hn : 0 < n)
    (h : Rounded Q lo hi A X) (hlen : 8*(sample lo hi X).length ≤ Q)
    (hw : 0 < w) (hd : 0 < δ) (hl : (w:ℝ) ≤ ν) (hr : ν ≤ ((w+δ:ℚ):ℝ)) :
    ‖spectrum n (Ico lo hi) A ν‖ ≤ (bound Q n (table (sample lo hi X)) w δ : ℝ) := by
  have ht := tail_sound h hn hw hl
  unfold bound
  dsimp only
  split
  · exact ht
  · rename_i hle
    rw [Rat.cast_min]
    exact le_min ht (chord_sound hQ hp hn h hlen hw hd (le_of_not_gt hle) hl hr)

end Mediation.Planes.Offset
