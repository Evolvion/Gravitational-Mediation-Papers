import Mediation.OrientationRegularity

/-! Ordering of the critical separations for any target strictly
between zero and one. The first comparison is weak at this level. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

def orientationTransition (A : Axes) (p : ℕ) (a b : Bool) (v c : ℝ) :=
  2 < c ∧ correlation A p a b c = v ∧ ∀ s, 2 < s →
    (v < correlation A p a b s ↔ s < c) ∧ (correlation A p a b s = v ↔ s = c) ∧
    (correlation A p a b s < v ↔ c < s)

theorem tilt_threshold (A : Axes) {p : ℕ} (hp : 0 < p) (a b : Bool)
    {v : ℝ} (hv : 0 < v) (hv' : v < 1) : ∃ c, orientationTransition A p a b v c := by
  obtain ⟨l,hl,h1⟩ := (eventually_mem_nhdsWithin.and
    ((tilt_contact A hp a b).eventually (lt_mem_nhds hv'))).exists
  obtain ⟨r,hr,h2⟩ := ((eventually_gt_atTop l).and
    ((tilt_decay A p a b).eventually (gt_mem_nhds hv))).exists
  obtain ⟨c,hc,he⟩ := intermediate_value_Ioo' hr.le
    ((tilt_continuous A hp a b).mono (show Set.Icc l r ⊆ Set.Ioi 2 from
      fun _ h => lt_of_lt_of_le (show 2 < l from hl) h.1)) (show v ∈ Set.Ioo _ _ from ⟨h2,h1⟩)
  have hc' : c ∈ Set.Ioi (2:ℝ) := lt_trans (show 2 < l from hl) hc.1
  refine ⟨c,hc',he,?_⟩
  intro s hs
  rw [← he]
  have h := tilt_decreases A hp a b
  exact ⟨h.lt_iff_gt hc' hs, ⟨fun h' => h.injOn hs hc' h', fun h' => by rw [h']⟩, h.lt_iff_gt hs hc'⟩

theorem ordered (A : Axes) {p : ℕ} (hp : 0 < p) {v : ℝ} (hv : 0 < v) (hv' : v < 1) :
    ∃ c22 c23 c33,
      orientationTransition A p true true v c22 ∧
      orientationTransition A p true false v c23 ∧
      orientationTransition A p false false v c33 ∧
      transition p v c33 ∧ c22 ≤ c23 ∧ c23 < c33 := by
  obtain ⟨x,hx⟩ := tilt_threshold A hp true true hv hv'
  obtain ⟨y,hy⟩ := tilt_threshold A hp true false hv hv'
  obtain ⟨z,hz⟩ := tilt_threshold A hp false false hv hv'
  have hg : transition p v z := by
    refine ⟨hz.1,(free_pair A p hz.1).symm.trans hz.2.1,?_⟩
    intro s hs
    rw [← free_pair A p hs]
    exact hz.2.2 s hs
  refine ⟨x,y,z,hx,hy,hz,hg,?_,?_⟩
  · by_contra! h
    have hc := (hx.2.2 y hy.1).1.mpr h
    exact hc.not_ge ((restriction_order A p hy.1).1.trans_eq hy.2.1)
  · apply (hg.2.2 y hy.1).1.mp
    exact hy.2.1.symm.trans_lt (restriction_order A p hy.1).2

end Mediation.Harmonic
