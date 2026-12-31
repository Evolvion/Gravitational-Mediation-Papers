import Mediation.BandBox
import Mediation.PlaneLongRate
import Mediation.RidgeThreshold

/-! A single finite decision suffices for the upper half of the
Paper II threshold. The short and long interaction regimes and the
imbalanced populations are covered analytically. -/

noncomputable section
namespace Mediation.Band
open Mediation.Cell Mediation.Planes
open Real

open Mediation.Twin Mediation.Overlap

theorem raw_bound (h : domain.Closed) {C D : ℝ} (hc : 1 ≤ C) (hd : 0.148 ≤ C*D)
    (r : Run) : |Mediation.Overlap.score r C D| ≤ 2 := by
  rcases le_or_gt (scaleH r.loc C) (5/3) with hl | hl
  · exact short (zero_lt_one.trans_le hc) (by linarith only [hd]) r hl
  rcases le_or_gt (scaleH r.loc C) 25 with hr | hr
  · obtain ⟨cells,hc'⟩ := h
    have hh : Partition 0.148 (5/3) 25 1 10 cells := by
      simpa [domain] using hc'
    exact hh.raw_middle hc hd r hl.le hr
  exact raw_long hc (by linarith only [hd]) r hr.le

theorem bracket (h : domain.Closed) {C : ℝ} (hc : 1 ≤ C) :
    0.14798844 < uStar C ∧ uStar C ≤ 0.148 := by
  refine ⟨Mediation.Ridge.sharp_lower hc,upper_reduction hc (by norm_num) ?_⟩
  intro r _
  exact raw_bound h hc (by rw [mul_div_cancel₀ _ (zero_lt_one.trans_le hc).ne']) r

theorem overlap (h : domain.Closed) {C : ℝ} (hc : 1 ≤ C) :
    1 / √(1+0.148/C^2) ≤ kStar C ∧ kStar C < 1 / √(1+0.14798844/C^2) := by
  refine ⟨?_,Mediation.Ridge.overlap_upper hc⟩
  rw [physical_threshold hc]
  have hp := (bracket h hc).1
  have hh : 0 < uStar C := by linarith only [hp]
  have := zero_lt_one.trans_le hc
  apply one_div_le_one_div_of_le (by positivity)
  exact Real.sqrt_le_sqrt (add_le_add_right
    (div_le_div_of_nonneg_right (bracket h hc).2 (sq_nonneg _)) _)

theorem from_tree {t : Tree} (h : t.verify domain = true) {C : ℝ} (hc : 1 ≤ C) :
    0.14798844 < uStar C ∧ uStar C ≤ 0.148 := bracket (Tree.sound h) hc

end Mediation.Band
