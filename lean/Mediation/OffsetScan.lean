import Mediation.OffsetBound

/-! Soundness of the adaptive scan. Each successful interval accounts
for every real point in it. Halving keeps the same left endpoint and
only a certified tail can close the scan. -/

noncomputable section
namespace Mediation.Planes.Offset
set_option maxHeartbeats 2600000

theorem scan_sound {terminal : ℚ → Bool} {accept : ℚ → ℚ → Bool} {cap : ℚ}
    (P : ℝ → Prop)
    (ht : ∀ w, 0 < w → terminal w = true → ∀ ν : ℝ, (w:ℝ) ≤ ν → P ν)
    (hc : ∀ w δ, 0 < w → 0 < δ → accept w δ = true →
      ∀ ν : ℝ, (w:ℝ) ≤ ν → ν ≤ ((w+δ:ℚ):ℝ) → P ν)
    {fuel : ℕ} {w δ : ℚ} (hw : 0 < w) (hd : 0 < δ)
    (pass : scan terminal accept cap fuel w δ = true) :
    ∀ ν : ℝ, (w:ℝ) ≤ ν → P ν := by
  induction fuel generalizing w δ with
  | zero => simp [scan] at pass
  | succ k ih =>
    rw [scan] at pass
    split at pass
    · exact ht w hw ‹_›
    · split at pass
      · contradiction
      · split at pass
        · intro ν hν
          rcases le_total ν ((w+δ:ℚ):ℝ) with hr | hr
          · exact hc w δ hw hd ‹_› ν hν hr
          · exact ih (by positivity) (by positivity) pass ν hr
        · exact ih hw (by positivity) pass

theorem double_left {w : ℚ} {ν : ℝ} (hl : (w:ℝ) ≤ ν) : ((2*w:ℚ):ℝ) ≤ 2*ν := by
  push_cast
  linarith

theorem double_right {w δ : ℚ} {ν : ℝ} (hr : ν ≤ ((w+δ:ℚ):ℝ)) :
    2*ν ≤ ((2*w+2*δ:ℚ):ℝ) := by
  push_cast at hr ⊢
  linarith

theorem length_ok {Q : ℕ} (hQ : Q = 10^24) {v : List ℤ} (h : v.length ≤ 16384) :
    8*v.length ≤ Q := by omega

theorem scalar_combine {den limit a b : ℚ} (hd : 0 < den) {x y : ℂ}
    (hx : ‖x‖ ≤ (a:ℝ)) (hy : ‖y‖ ≤ (b:ℝ)) (h : a+b^2/den < limit) :
    ‖x‖+‖y‖^2/(den:ℝ) ≤ (limit:ℝ) := by
  apply (add_le_add hx (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg y) hy 2) (by exact_mod_cast hd.le : 0 ≤ (den:ℝ)))).trans
  exact_mod_cast h.le

theorem matrix_combine {limit a : ℚ} {x : ℂ} (hx : ‖x‖ ≤ (a:ℝ)) (h : a^2 < limit) :
    ‖x‖^2 ≤ (limit:ℝ) := by
  apply (pow_le_pow_left₀ (norm_nonneg x) hx 2).trans
  exact_mod_cast h.le

end Mediation.Planes.Offset
