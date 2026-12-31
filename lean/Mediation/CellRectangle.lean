import Mediation.CellPopulation

/-! Paper II, continuous parameter cells. The four corners with both
coherence signs bound the entire closed rectangle for fixed responses.
The half-CHSH convention charges √2 times the interaction error. -/

noncomputable section
namespace Mediation.Cell
open MeasureTheory Real
set_option maxHeartbeats 1300000

def Corner (L R E : ℝ → ℝ) (h q v D : ℝ) : Prop :=
  |score L R E h (pop q) (1-pop q) v| ≤ D ∧
  |score L R E h (pop q) (1-pop q) (-v)| ≤ D

def Edge (L R E : ℝ → ℝ) (h l m u D : ℝ) : Prop :=
  Corner L R E h l (boost l m * exp (-u*h)) D ∧
  Corner L R E h m (boost l m * exp (-u*h)) D

variable {L R E : ℝ → ℝ} {M h z y l q m u v D : ℝ}

theorem Tests.of_continuous (cl : Continuous L) (cr : Continuous R) (ce : Continuous E)
    (bl : ∀ t, |L t| ≤ M) (br : ∀ t, |R t| ≤ M) (be : ∀ t, |E t| ≤ M) : Tests L R E M :=
  ⟨⟨cl.aestronglyMeasurable,bl⟩,⟨cr.aestronglyMeasurable,br⟩,⟨ce.aestronglyMeasurable,be⟩⟩

theorem flip_score (L R E : ℝ → ℝ) (h a b v : ℝ) :
    score L R E h a b (-v) = score L R (-E) h a b v := by
  unfold score
  simp only [Pi.neg_apply,mul_neg,neg_mul]

theorem Corner.reduce (c : Corner L R E h q (boost l m * v) D)
    (w : Tests L R E M) (hh : 0 < h) :
    |diagonalTerm (expect (density h) L) (expect (density h) R) q| +
      |boost l m*amp q*(2*v*expect (density h) E)| ≤ D := by
  obtain ⟨p,r⟩ := c
  rw [w.score_eq hh] at p r
  apply signed_sum
  · apply le_trans _ p
    exact le_of_eq (congrArg (fun t : ℝ => |t|) (by unfold diagonalTerm amp; ring))
  · apply le_trans _ r
    exact le_of_eq (congrArg (fun t : ℝ => |t|) (by unfold diagonalTerm amp; ring))

theorem Edge.population (edge : Edge L R E h l m u D) (w : Tests L R E M)
    (hh : 0 < h) (hl : 0 < l) (hq : l ≤ q) (hm : q ≤ m) :
    |score L R E h (pop q) (1-pop q) (exp (-u*h))| ≤ D := by
  have pq := hl.trans_le hq
  obtain ⟨_,_,a⟩ := blend_exists (pop_le hl.le hq) (pop_le pq.le hm)
  have p := population_mix hl (pq.trans_le hm) a (edge.1.reduce w hh) (edge.2.reduce w hh)
  rw [w.score_eq hh]
  apply le_trans _ p
  exact le_of_eq (congrArg (fun t : ℝ => |t|) (by unfold diagonalTerm amp; ring))

/-- The responses are held fixed over the whole rectangle. The corner
checks can therefore be used with the same lower frequency constraint
at both ends, including the physically enlarged upper edge. -/
theorem Tests.rectangle (w : Tests L R E M)
    (hz : 0 < z) (hh : z ≤ h) (hy : h ≤ y)
    (hl : 0 < l) (hq : l ≤ q) (hm : q ≤ m) (hu : 0 ≤ u)
    (low : Edge L R E z l m u D) (high : Edge L R E y l m u D) :
    |score L R E h (pop q) (1-pop q) (exp (-u*h))| ≤ D + interactionError z y * M := by
  obtain ⟨r,s,a⟩ := blend_exists hh hy
  have e := w.interaction hz hh hy a hu (pop_nonneg q) (complement_pos q).le (by ring)
  have p := a.abs_mix (low.population w hz hl hq hm)
    (high.population w ((hz.trans_le hh).trans_le hy) hl hq hm)
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp p).1,(abs_le.mp e).1],
    by linarith only [(abs_le.mp p).2,(abs_le.mp e).2]⟩

theorem Tests.half_CHSH (w : Tests L R E (√2))
    (hz : 0 < z) (hh : z ≤ h) (hy : h ≤ y)
    (hl : 0 < l) (hq : l ≤ q) (hm : q ≤ m) (hu : 0 ≤ u)
    (low : Edge L R E z l m u (1-interactionError z y*√2))
    (high : Edge L R E y l m u (1-interactionError z y*√2)) :
    |score L R E h (pop q) (1-pop q) (exp (-u*h))| ≤ 1 := by
  simpa only [sub_add_cancel] using w.rectangle hz hh hy hl hq hm hu low high

end Mediation.Cell
