import Mediation.CellRaw

/-! The recursive rectangle structure of the compact pass. The partition
rules reduce coverage to matching split boundaries and checked leaves.
They do not require a separate universal coverage proposition. -/

noncomputable section
namespace Mediation.Cell
open Mediation.Twin
set_option maxHeartbeats 1300000

inductive Partition (u : ℝ) : ℝ → ℝ → ℝ → ℝ → List Rectangle → Prop where
  | leaf (T : Rectangle) (v : T.Valid) (rate : T.rate ≤ u) :
      Partition u T.h₀ T.h₁ T.q₀ T.q₁ [T]
  | interaction {z h y l p A B} (lower : Partition u z h l p A)
      (upper : Partition u h y l p B) : Partition u z y l p (A++B)
  | population {z y l q p A B} (lower : Partition u z y l q A)
      (upper : Partition u z y q p B) : Partition u z y l p (A++B)

namespace Partition

variable {u z y l p C D : ℝ} {cells : List Rectangle}

theorem checked (c : Partition u z y l p cells) :
    ∀ T ∈ cells, T.Valid ∧ T.rate ≤ u := by
  induction c with
  | leaf T v r => simpa only [List.mem_singleton,forall_eq] using And.intro v r
  | interaction _ _ left right | population _ _ left right =>
    intro T ht
    exact (List.mem_append.mp ht).elim (left T) (right T)

theorem covered (c : Partition u z y l p cells) (h q : ℝ) :
    z ≤ h → h ≤ y → l ≤ q → q ≤ p → ∃ T ∈ cells, T.Contains h q := by
  induction c with
  | leaf T _ _ =>
    intro a b d e
    exact ⟨T,by simp,a,b,d,e⟩
  | @interaction _ k _ _ _ _ _ _ _ left right =>
    intro a b d e
    rcases le_total h k with x|x
    · obtain ⟨T,m,t⟩ := left a x d e
      exact ⟨T,List.mem_append_left _ m,t⟩
    · obtain ⟨T,m,t⟩ := right x b d e
      exact ⟨T,List.mem_append_right _ m,t⟩
  | @population _ _ _ k _ _ _ _ _ left right =>
    intro a b d e
    rcases le_total q k with x|x
    · obtain ⟨T,m,t⟩ := left a b d x
      exact ⟨T,List.mem_append_left _ m,t⟩
    · obtain ⟨T,m,t⟩ := right a b x e
      exact ⟨T,List.mem_append_right _ m,t⟩

theorem cover (c : Partition u (5/3) 25 1 10 cells) : Cover cells u :=
  ⟨c.checked,c.covered⟩

theorem raw_middle (c : Partition 0.148 (5/3) 25 1 10 cells) (hc : 1 ≤ C) (hd : 0.148 ≤ C*D)
    (r : Mediation.Overlap.Run) (lo : 5/3 ≤ scaleH r.loc C) (hi : scaleH r.loc C ≤ 25) :
    |Mediation.Overlap.score r C D| ≤ 2 :=
  c.cover.raw (by norm_num) hc hd r lo hi

end Partition

end Mediation.Cell
