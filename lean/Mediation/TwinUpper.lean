import Mediation.TwinBound
import Mediation.ThresholdOrder

/-! Consequences in the physical coordinates of Paper II. The
short-interaction exclusion survives a modest decrease of the mismatch
parameter to 0.1475. Without any interaction cutoff the same construction
already halves the coarse universal upper bound. -/

noncomputable section
namespace Mediation.Twin
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000


theorem scale_nonneg {C : ℝ} (hc : 0<C) (x : Bool → ℝ) : 0 ≤ scaleH x C :=
  div_nonneg (sq_nonneg _) (by positivity)

theorem scale_decay {C : ℝ} (hc : 0<C) (x : Bool → ℝ) (D : ℝ) :
    decayD x D = C*D*scaleH x C := by
  unfold decayD scaleH
  field_simp

theorem short {C D : ℝ} (hc : 0<C) (hu : 0.1475 ≤ C*D) (r : Run)
    (hh : scaleH r.loc C ≤ 5/3) : |score r C D| ≤ 2 := by
  apply raw_bound hc
  rw [scale_decay hc]
  exact Or.inr ⟨hh,mul_le_mul_of_nonneg_right hu (scale_nonneg hc _)⟩

theorem all_times {C D : ℝ} (hc : 0<C) (hu : 1/2 ≤ C*D) (r : Run) :
    |score r C D| ≤ 2 := by
  apply raw_bound hc
  rw [scale_decay hc]
  exact Or.inl (by linarith only [mul_le_mul_of_nonneg_right hu (scale_nonneg hc r.loc)])

theorem upper_cut {C : ℝ} (hc : 1 ≤ C) : uStar C ≤ 1/2 := by
  have hp := zero_lt_one.trans_le hc
  apply (uStar_lub hc).2
  rintro a ⟨_,r,h⟩
  by_contra! h'
  exact h.not_ge (all_times hp (by rw [mul_div_cancel₀ _ hp.ne']; exact h'.le) r)

theorem upper_reduction {C u : ℝ} (hc : 1 ≤ C) (hu : 0.1475 ≤ u)
    (hl : ∀ r : Run, 5/3 < scaleH r.loc C → |score r C (u/C)| ≤ 2) :
    uStar C ≤ u := by
  have hp := zero_lt_one.trans_le hc
  have hn : ¬ Wins C (u/C) := by
    rintro ⟨r,h⟩
    apply h.not_ge
    rcases le_or_gt (scaleH r.loc C) (5/3) with h'|h'
    · exact short hp (by rw [mul_div_cancel₀ _ hp.ne']; exact hu) r h'
    · exact hl r h'
  by_contra! hw
  rw [uStar,mul_comm,← div_lt_iff₀ hp] at hw
  exact hn ((winning_iff hc (div_nonneg (by linarith only [hu]) hp.le)).mpr hw)

end Mediation.Twin
