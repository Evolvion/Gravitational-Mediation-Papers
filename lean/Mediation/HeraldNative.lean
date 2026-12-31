import Mediation.HeraldHull

/-! Sharp suprema for two-qubit matrices. The inputs mention only
which states the protocol class contains and the normal-form history
reduction. Both observables are computed on the physical matrices. -/

noncomputable section
namespace Mediation.Herald
open Matrix Set
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500
open Mediation.Limits

def heralded : Set Native :=
  {ρ | ρ.trace = 1 ∧ ∃ P, 0 < P ∧ Produced (P • ρ) (1-P)}

def resetOutputs : Set Native := {ρ | Unconditional ρ}

def deficient (S : Set Native) := {ρ ∈ S | ρ.det = 0}

def readings (S : Set Native) : Set Output :=
  {u | ∃ p, emitted p ∈ S ∧ u = read p}

theorem readings_singular {S : Set Native} :
    singulars (readings S) ⊆ readings (deficient S) := by
  rintro _ ⟨⟨p,hp,rfl⟩,hd⟩
  exact ⟨p,⟨hp,(emitted_det p).trans hd⟩,rfl⟩

theorem readings_limits {S : Set Native} (h : heralded ⊆ S ∨ resetOutputs ⊆ S) :
    (bell (triplet s3),s3,s3/2) ∈ closure (readings (deficient S)) ∧
    (bell (axial (s4,0)),s4,s4/2) ∈ closure (readings S) := by
  have step {T : Set Output} (k : T ⊆ readings S) :
      singulars T ⊆ readings (deficient S) := by
    exact fun _ e => readings_singular ⟨k e.1,e.2⟩
  obtain ⟨a,b,c,d⟩ := physical_limits
  rcases h with l|r
  · have t : conditioned ⊆ readings S := by
      rintro _ ⟨p,P,hp,hq,rfl⟩
      exact ⟨p,l ⟨emitted_trace _,P,hp,hq⟩,rfl⟩
    exact ⟨closure_mono (step t) a,closure_mono t b⟩
  have t : deterministic ⊆ readings S := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨p,r hp,rfl⟩
  exact ⟨closure_mono (step t) c,closure_mono t d⟩

theorem native_pair {S : Set Native} {A : PairMatrix} {s : ℝ}
    (upper : ∀ ρ ∈ S, 2*nativeNeg ρ ≤ nativeConc ρ ∧ nativeConc ρ ≤ s)
    (h : (A,s,s/2) ∈ closure (readings S)) :
    IsLUB (nativeConc '' S) s ∧ IsLUB (nativeNeg '' S) (s/2) := by
  constructor
  · constructor
    · rintro _ ⟨ρ,hρ,rfl⟩
      exact (upper ρ hρ).2
    intro t ht
    have incl : readings S ⊆ {u | u.2.1 ≤ t} := by
      rintro _ ⟨p,hp,rfl⟩
      exact (read_score p).trans ((upper _ hp).1.trans (ht ⟨_,hp,rfl⟩))
    exact closure_minimal incl (isClosed_le (by fun_prop) continuous_const) h
  constructor
  · rintro _ ⟨ρ,hρ,rfl⟩
    linarith only [(upper ρ hρ).1,(upper ρ hρ).2]
  intro t ht
  have incl : readings S ⊆ {u | u.2.2 ≤ t} := by
    rintro _ ⟨p,hp,rfl⟩
    exact (emitted_neg p).symm.trans_le (ht ⟨_,hp,rfl⟩)
  exact closure_minimal incl (isClosed_le (by fun_prop) continuous_const) h

/-- State-space form of the four least upper bounds. The single upper
hypothesis concerns smooth normal-form histories for regular branches
and membership of allowed states in their closed convex hull. -/
theorem native_suprema {S : Set Native} (upper : S ⊆ closedConvexHull ℝ regular)
    (allowed : heralded ⊆ S ∨ resetOutputs ⊆ S) :
    IsLUB (nativeConc '' deficient S) s3 ∧ IsLUB (nativeNeg '' deficient S) (s3/2) ∧
    IsLUB (nativeConc '' S) s4 ∧ IsLUB (nativeNeg '' S) (s4/2) := by
  obtain ⟨a,b⟩ := readings_limits allowed
  have three := native_pair (S:=deficient S) (fun ρ h => by
    have d : (ordered ρ).det = 0 := by rw [ordered,Matrix.det_reindex_self,h.2]
    exact ⟨histories_neg (upper h.1),(singular_mixture (histories_mixture (upper h.1)) d).1⟩) a
  have four := native_pair (S:=S) (fun _ h =>
    ⟨histories_neg (upper h),(mixture_upper (histories_mixture (upper h))).1⟩) b
  exact ⟨three.1,three.2,four⟩

end Mediation.Herald
