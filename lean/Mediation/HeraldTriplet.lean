import Mediation.HeraldFirst

/-! Appendix D, first-stage attainability. A compact maximal point in
the closure must be the target, since otherwise one positive-duration
filtered interval advances it. This argument uses only finite products. -/

noncomputable section
namespace Mediation.Herald
open Mediation.Spin Mediation.Limits Filter Set Topology
set_option maxHeartbeats 2600000

/-- Starting from the parallel-spin mixture, each finite step has
positive trace and exactly preserves the triplet subspace. -/
inductive First : ℝ → Prop where
  | start : First 0
  | advance {s p d : ℝ} {x u : Axis} (before : First s)
      (ho : ortho x u) (hg : len u < len x) (hd : 0 < d)
      (live : 0 < traceAt x u (triplet s) d) (range : p ∈ Ioo (0:ℝ) 1)
      (result : turn x u (triplet s) d = triplet p) : First p

def firsts : Set ℝ := {s | First s}

theorem first_domain {s : ℝ} (h : First s) : 0 ≤ s ∧ s < 1 := by
  cases h with
  | start => norm_num
  | advance _ _ _ _ _ r _ => exact ⟨r.1.le,r.2⟩

theorem first_closure {s d : ℝ} {x u : Axis} (hs : s ∈ closure firsts)
    (ho : ortho x u) (hg : len u < len x) (hd : 0 < d)
    (live : 0 < traceAt x u (triplet s) d) (range : nextOne x u s d ∈ Ioo (0:ℝ) 1) :
    nextOne x u s d ∈ closure firsts := by
  have ct : Continuous triplet := by unfold triplet; fun_prop
  have tc : Continuous (fun z => traceAt x u (triplet z) d) := (trace_cont x u d).comp ct
  have c : ContinuousAt (fun z => nextOne x u z d) s :=
    ((turn_cont live).comp ct.continuousAt).snd.neg
  apply advance_closure hs c
  filter_upwards [close_gt tc.continuousAt live,close_gt c range.1,close_lt c range.2]
    with z hz hp hq
  intro before
  exact First.advance before ho hg hd hz ⟨hp,hq⟩ (triplet_preserved ho hz)

theorem improve_triplet {s b : ℝ} (h : s ∈ closure firsts) (hs : 0 ≤ s) (hu : s < b)
    (hb : b ≤ s3) : ∃ p ∈ closure firsts, s < p ∧ p < b := by
  obtain ⟨e,he,sp⟩ := finite_choice hs (hu.trans_le hb)
  obtain ⟨ho,hg⟩ := valid_vectors (select s) (by norm_num : (1:ℝ)^2 ≤ 1) he
  let x := X (select s) e
  let u := U (select s) 1 e
  have at0 : nextOne x u s 0 = s := by
    rw [nextOne,(at_zero x u (triplet s)).2]
    simp [triplet]
  have der : HasDerivAt (nextOne x u s) (speedOne s e) 0 := triplet_derivative hs he.1
  have a := advance_pos der sp
  rw [at0] at a
  have v := close_lt der.continuousAt (at0.trans_lt hu)
  have f : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d ∧ 0 < traceAt x u (triplet s) d ∧
      s < nextOne x u s d ∧ nextOne x u s d < b :=
    (show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
      ((trace_live x u (triplet s)).and (a.and (v.filter_mono nhdsWithin_le_nhds)))
  obtain ⟨_,hd,hl,l,r⟩ := f.exists
  exact ⟨_,first_closure h ho hg hd hl ⟨hs.trans_lt l,by linarith only [r,hb,rank_three]⟩,l,r⟩

/-- Every intermediate value, including the boundary, belongs to the
closure of the finite triplet pulse protocols. -/
theorem first_target {b : ℝ} (hb : b ∈ Icc (0:ℝ) s3) : b ∈ closure firsts := by
  have compact : IsCompact (Icc 0 b ∩ closure firsts) :=
    isCompact_Icc.inter_right isClosed_closure
  have ne : (Icc 0 b ∩ closure firsts).Nonempty :=
    ⟨0,left_mem_Icc.mpr hb.1,subset_closure (show 0 ∈ firsts from First.start)⟩
  obtain ⟨s,⟨hs,h⟩,maximal⟩ := compact.exists_isMaxOn ne continuousOn_id
  rcases hs.2.eq_or_lt with rfl|u
  · exact h
  obtain ⟨p,hp,l,r⟩ := improve_triplet h hs.1 u hb.2
  exact False.elim (l.not_ge (isMaxOn_iff.mp maximal p ⟨⟨hs.1.trans l.le,r.le⟩,hp⟩))

theorem first_limit : s3 ∈ closure firsts :=
  first_target ⟨by linarith only [rank_three],le_rfl⟩

end Mediation.Herald
