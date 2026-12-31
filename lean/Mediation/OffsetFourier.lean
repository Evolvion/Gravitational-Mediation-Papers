import Mediation.OffsetScan

/-! Simultaneous all-frequency certificates for the scalar and matrix
plane tests in Paper II. The input ranges need not have the same size
or the same lower index. Each field is a real coefficient sequence
together with an integer approximation within one unit at scale Q. -/

noncomputable section
namespace Mediation.Planes.Offset
open Finset
set_option maxHeartbeats 2600000

variable {Q : ℕ} {n lo hi lo' hi' : ℤ} {A B : ℤ → ℝ} {X Y : ℤ → ℤ}
  {low den limit : ℚ} {fuel : ℕ}

theorem scalar_sound (hQ : Q = 10^24) (hn : 0 < n) (hlow : 0 < low) (hden : 0 < den)
    (hO : Rounded Q lo hi A X) (hD : Rounded Q lo' hi' B Y)
    (lO : (sample lo hi X).length ≤ 16384) (lD : (sample lo' hi' Y).length ≤ 16384)
    (pass : scalar Q n (sample lo hi X) (sample lo' hi' Y) low den limit fuel = true) :
    ∀ ν : ℝ, (low:ℝ) ≤ ν →
      ‖spectrum n (Ico lo hi) A (2*ν)‖ + ‖spectrum n (Ico lo' hi') B ν‖^2 / (den:ℝ)
        ≤ (limit:ℝ) := by
  have hp : 0 < Q := by rw [hQ]; positivity
  unfold scalar at pass
  dsimp only at pass
  refine scan_sound _ ?_ ?_ hlow (by positivity) pass
  · intro w hw ht ν hν
    exact scalar_combine hden (tail_sound hO hn (by positivity) (double_left hν))
      (tail_sound hD hn hw hν) (of_decide_eq_true ht)
  · intro w δ hw hd hc ν hl hr
    exact scalar_combine hden (bound_sound hQ.le hp hn hO (length_ok hQ lO)
      (by positivity) (by positivity) (double_left hl) (double_right hr))
      (bound_sound hQ.le hp hn hD (length_ok hQ lD) hw hd hl hr) (of_decide_eq_true hc)

theorem matrix_sound (hQ : Q = 10^24) (hn : 0 < n) (hlow : 0 < low)
    (hO : Rounded Q lo hi A X) (lO : (sample lo hi X).length ≤ 16384)
    (pass : matrix Q n (sample lo hi X) low limit fuel = true) :
    ∀ ν : ℝ, (low:ℝ) ≤ ν → ‖spectrum n (Ico lo hi) A ν‖^2 ≤ (limit:ℝ) := by
  have hp : 0 < Q := by rw [hQ]; positivity
  unfold matrix at pass
  dsimp only at pass
  refine scan_sound _ ?_ ?_ hlow (by positivity) pass
  · intro w hw ht ν hν
    exact matrix_combine (tail_sound hO hn hw hν) (of_decide_eq_true ht)
  · intro w δ hw hd hc ν hl hr
    exact matrix_combine (bound_sound hQ.le hp hn hO (length_ok hQ lO) hw hd hl hr)
      (of_decide_eq_true hc)

end Mediation.Planes.Offset
