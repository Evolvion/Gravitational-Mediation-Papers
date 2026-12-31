import Mediation.HeraldObserve
import Mediation.HeraldReset

/-! Paper II, Appendix D. Conditional sharpness theorem.
The hypotheses separate the two physical identifications from the proofs
of the differential barriers and the finite-pulse approximation. -/

noncomputable section
namespace Mediation.Herald
open Mediation.Limits Set Filter
set_option maxHeartbeats 2600000

/-- S consists of outputs with their two scores. Members obey the
Bell-coordinate history reduction and score convexity. The exact
16-coordinate pulses can be implemented, either heralded or in reset
slots with positive success probability. No bound or limit on the
reachable scores is included in these hypotheses. -/
structure Reduction (S : Set Output) : Prop where
  histories : ∀ u ∈ S, Mixture u.1 u.2.1 u.2.2
  triplets : ∀ s, First s → Realizes S (triplet s)
  axialSteps : ∀ p, Second p → Realizes S (axial p)

def concValues (S : Set Output) := (fun u : Output => u.2.1) '' S
def negValues (S : Set Output) := (fun u : Output => u.2.2) '' S

theorem triplet_limit {S : Set Output} (h : ∀ s, First s → Realizes S (triplet s)) :
    (bell (triplet s3),s3,s3/2) ∈ closure (singulars S) := by
  have ct : Continuous triplet := by unfold triplet; fun_prop
  have e := (triplet_read (s:=s3) (by linarith only [rank_three])
    (by linarith only [rank_three])).2
  rw [← e, ← closure_closure (s:=singulars S)]
  apply advance_closure first_limit (read_cont.comp ct).continuousAt
  exact Eventually.of_forall (fun s hs => realization_triplet (h s hs))

theorem axial_limit {S : Set Output} (h : ∀ p, Second p → Realizes S (axial p)) :
    (bell (axial (s4,0)),s4,s4/2) ∈ closure S := by
  have e := (axial_read (s:=s4) (t:=0) (by linarith only [rank_four])
    (by linarith only [rank_four]) (by norm_num)).2
  rw [← e, ← closure_closure (s:=S)]
  apply advance_closure second_limit (read_cont.comp axial_cont).continuousAt
  exact Eventually.of_forall (fun p hp => realization_limit (h p hp))

theorem sharp_pair {S : Set Output} {A : PairMatrix} {s : ℝ}
    (upper : ∀ u ∈ S, u.2.1 ≤ s ∧ u.2.2 ≤ s/2) (reach : (A,s,s/2) ∈ closure S) :
    IsLUB (concValues S) s ∧ IsLUB (negValues S) (s/2) := by
  constructor
  · apply isLUB_of_mem_closure
    · rintro _ ⟨u,hu,rfl⟩
      exact (upper u hu).1
    apply advance_closure (f:=fun u : Output => u.2.1) reach (by fun_prop)
    exact Eventually.of_forall (fun u hu => ⟨u,hu,rfl⟩)
  · apply isLUB_of_mem_closure
    · rintro _ ⟨u,hu,rfl⟩
      exact (upper u hu).2
    apply advance_closure (f:=fun u : Output => u.2.2) reach (by fun_prop)
    exact Eventually.of_forall (fun u hu => ⟨u,hu,rfl⟩)

/-- The four least upper bounds, for the operational model satisfying
the stated reduction. The construction uses no common lower bound on
success probability or upper bound on the number of pulses. -/
theorem sharp_suprema {S : Set Output} (r : Reduction S) :
    IsLUB (concValues (singulars S)) s3 ∧ IsLUB (negValues (singulars S)) (s3/2) ∧
    IsLUB (concValues S) s4 ∧ IsLUB (negValues S) (s4/2) := by
  have three := sharp_pair (S:=singulars S)
    (fun u hu => singular_mixture (r.histories u hu.1) hu.2) (triplet_limit r.triplets)
  have four := sharp_pair (S:=S) (fun u hu => by
    obtain ⟨c,n,_⟩ := mixture_upper (r.histories u hu)
    exact ⟨c,n⟩) (axial_limit r.axialSteps)
  exact ⟨three.1,three.2,four⟩

end Mediation.Herald
