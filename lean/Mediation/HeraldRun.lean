import Mediation.HeraldTwirl
import Mediation.HeraldSharp

/-! Exact finite histories with positive success probability. The only
interaction in Run is the constant unit-rate bare generator. Every
normalized auxiliary pulse sequence used for the lower bound is realized
by a Run, with explicit contraction and finite randomization conditions. -/

noncomputable section
namespace Mediation.Herald
open Mediation.Spin Mediation.Limits Set Matrix
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

def pole : Fin 4 → Quad := ![![1,1,0,0],![1,-1,0,0],![1,0,1,0],![1,0,-1,0]]

theorem pole_state (i : Fin 4) :
    let A := (1/2:ℝ) • encode (pole i)
    A.PosSemidef ∧ A.trace = 1 := by
  let A := (1/2:ℝ) • encode (pole i)
  have e : Aᴴ * A = A := by
    ext j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Matrix.mul_apply,Fin.sum_univ_two] <;>
      norm_num [A,pole,encode,Complex.real_smul,map_ofNat] <;> ring_nf <;>
      norm_num [Complex.I_sq]
  have p := Matrix.posSemidef_conjTranspose_mul_self A
  rw [e] at p
  refine ⟨p,?_⟩
  fin_cases i <;> norm_num [pole,encode,Matrix.trace,Complex.real_smul,Fin.sum_univ_two]

theorem parallel_start : Matrix.of (state (triplet 0)) =
    (1/4:ℝ) • ∑ i, vecMulVec (pole i) (pole i) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [state,triplet,raw,frame,pole,vecMulVec,Fin.sum_univ_four,vecHead,vecTail]

/-- Every pulse in this restricted class uses bare propagation surrounded
by the same two local contraction filters on Alice and Bob. The joint
probability is multiplied by q after conditioning on their successes. -/
inductive Run : Plane → ℝ → Prop where
  | start : Run (triplet 0) 1
  | phase {p P v} (before : Run p P)
      (step : Matrix.of (state p)*(transfer (quarter*quarter))ᵀ = Matrix.of (state v)) :
      Run v P
  | filter {p P v q d} {F G : Local} (before : Run p P) (hf : valid F) (hg : valid G)
      (hd : 0 < d) (hq : q ∈ Ioc (0:ℝ) 1)
      (step : average (filteredPulse F G (state p) d) = q • state v) : Run v (P*q)

theorem run_probability {p P} (r : Run p P) : P ∈ Ioc (0:ℝ) 1 := by
  induction r with
  | start => norm_num
  | phase _ _ ih => exact ih
  | filter _ _ _ _ hq _ ih =>
    exact ⟨mul_pos ih.1 hq.1,(mul_le_of_le_one_left hq.1.le ih.2).trans hq.2⟩

theorem advance_run {p v : Plane} {P d : ℝ} {x u : Axis} (before : Run p P) (ho : ortho x u)
    (hg : len u < len x) (hd : 0 < d) (live : 0 < traceAt x u p d) (res : turn x u p d = v) :
    ∃ Q, Run v Q := by
  obtain ⟨F,G,δ,hF,hG,hδ,hq,k⟩ := implement ho hg hd live
  refine ⟨_,Run.filter before hF hG hδ hq ?_⟩
  rw [average_normalized hq.1,k,res]

theorem first_run {s} (h : First s) : ∃ P, Run (triplet s) P := by
  induction h with
  | start => exact ⟨1,Run.start⟩
  | advance _ ho hg hd live _ res ih =>
    obtain ⟨_,r⟩ := ih
    exact advance_run r ho hg hd live res

theorem second_run {v} (h : Second v) : ∃ P, Run (axial v) P := by
  induction h with
  | @start s first =>
    obtain ⟨P,r⟩ := first_run first
    exact ⟨P,Run.phase r (by rw [flip]; exact bob_phase _)⟩
  | advance _ ho hg hd live _ _ res ih =>
    obtain ⟨_,r⟩ := ih
    exact advance_run r ho hg hd live res

def successes : Set Output := {u | ∃ p P, Run p P ∧ u = read p}
def repeated : Set Output := {u | ∃ p P n, Run p P ∧ u = read (slots p P n)}

/-- Inclusion of the concrete runs produces the pulse realization
conditions used by the sharpness theorem, for either success convention. -/
theorem runs_realized {S : Set Output} (includeRuns : successes ⊆ S ∨ repeated ⊆ S)
    {p : Plane} (h : ∃ P, Run p P) : Realizes S p := by
  obtain ⟨P,r⟩ := h
  rcases includeRuns with h|h
  · exact Or.inl (h ⟨p,P,r,rfl⟩)
  · exact Or.inr ⟨P,run_probability r,fun n => h ⟨p,P,n,r,rfl⟩⟩

/-- Only the upper reduction remains if all allowed outputs contain the
explicit constant-generator protocols. The two sets of finite runs are
defined independently of any terminal score threshold. -/
theorem operational_suprema {S : Set Output}
    (upper : ∀ u ∈ S, Mixture u.1 u.2.1 u.2.2)
    (includeRuns : successes ⊆ S ∨ repeated ⊆ S) :
    IsLUB (concValues (singulars S)) s3 ∧ IsLUB (negValues (singulars S)) (s3/2) ∧
    IsLUB (concValues S) s4 ∧ IsLUB (negValues S) (s4/2) :=
  sharp_suprema ⟨upper,fun _ h => runs_realized includeRuns (first_run h),
    fun _ h => runs_realized includeRuns (second_run h)⟩

/-- The two endpoint triples are limits of concrete protocols. This
assertion makes no history, convexity or upper reduction assumptions. -/
theorem achievable_limits :
    (bell (triplet s3),s3,s3/2) ∈ closure (singulars successes) ∧
    (bell (axial (s4,0)),s4,s4/2) ∈ closure successes ∧
    (bell (triplet s3),s3,s3/2) ∈ closure (singulars repeated) ∧
    (bell (axial (s4,0)),s4,s4/2) ∈ closure repeated := by
  exact ⟨triplet_limit (fun _ h => runs_realized (Or.inl (Subset.refl _)) (first_run h)),
    axial_limit (fun _ h => runs_realized (Or.inl (Subset.refl _)) (second_run h)),
    triplet_limit (fun _ h => runs_realized (Or.inr (Subset.refl _)) (first_run h)),
    axial_limit (fun _ h => runs_realized (Or.inr (Subset.refl _)) (second_run h))⟩

end Mediation.Herald
