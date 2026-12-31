import Mediation.HeraldIndex

/-! Successful branches and unconditional reset protocols, expressed
entirely in Kraus operators on two qubits. On failure reset to a fresh
protocol. On success leave the stationary output in the channel during
the remaining slots. -/

noncomputable section
namespace Mediation.Herald
open Mediation.Spin Matrix
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500
open Mediation.Limits Set

inductive Unconditional : Native → Prop where
  | done {ρ} (h : Produced ρ 0) : Unconditional ρ
  | retry {ρ σ r} (trial : Produced ρ r) (idle : ∀ d : ℝ, 0 ≤ d → evolve d ρ = ρ)
      (onMiss : Unconditional σ) : Unconditional (ρ + r • σ)

theorem Unconditional.valid {ρ} (h : Unconditional ρ) :
    ρ.PosSemidef ∧ ρ.trace.re = 1 := by
  induction h with
  | done h => exact ⟨h.balance.1,by simpa using h.balance.2.2⟩
  | retry trial _ _ ih =>
    refine ⟨trial.balance.1.add (ih.1.smul trial.balance.2.1),?_⟩
    rw [trace_add,trace_smul,Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,ih.2,mul_one]
    exact trial.balance.2.2

theorem emitted_idle (p : Plane) (d : ℝ) : evolve d (emitted p) = emitted p := by
  rw [emitted,← evolve_eq,stationary]

theorem emitted_mix (p q : Plane) (P : ℝ) :
    emitted (P • p + (1-P) • q) = P • emitted p + (1-P) • emitted q := by
  have e : Matrix.of (state (P • p + (1-P) • q)) =
      P • Matrix.of (state p) + (1-P) • Matrix.of (state q) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [state,raw,frame]
  rw [emitted,asMatrix,e,map_add,map_smul,map_smul]
  rfl

theorem Run.unconditional {p P} (r : Run p P) (n : ℕ) :
    Unconditional (emitted (slots p P n)) := by
  induction n with
  | zero => rw [no_slots]; exact .done emitted_start
  | succ n ih =>
    rw [next_slot,emitted_mix]
    exact .retry r.produced (fun d _ => by rw [scale_evolve,emitted_idle]) ih

/-- Only the final state is read in the Bell frame. Neither set uses a
numerical threshold or an auxiliary filtered generator. -/
def conditioned : Set Output :=
  {u | ∃ p P, 0 < P ∧ Produced (P • emitted p) (1-P) ∧ u = read p}

def deterministic : Set Output :=
  {u | ∃ p, Unconditional (emitted p) ∧ u = read p}

theorem conditioned_inclusion : successes ⊆ conditioned := by
  rintro _ ⟨p,P,h,rfl⟩
  exact ⟨p,P,(run_probability h).1,h.produced,rfl⟩

theorem deterministic_inclusion : repeated ⊆ deterministic := by
  rintro _ ⟨p,P,n,h,rfl⟩
  exact ⟨_,h.unconditional n,rfl⟩

theorem physical_readout {u : Output} (h : u ∈ conditioned ∪ deterministic) :
    ∃ p, (emitted p).PosSemidef ∧ (emitted p).trace = 1 ∧ u = read p ∧
      (emitted p).det = u.1.det ∧ (∀ i, 0 ≤ populations p i) := by
  have k : ∃ p, (emitted p).PosSemidef ∧ u = read p := by
    rcases h with ⟨p,P,hP,a,rfl⟩|⟨p,a,rfl⟩
    · have e := a.balance.1.smul (inv_nonneg.mpr hP.le)
      rw [inv_smul_smul₀ hP.ne'] at e
      exact ⟨_,e,rfl⟩
    · exact ⟨_,a.valid.1,rfl⟩
  obtain ⟨p,hp,rfl⟩ := k
  exact ⟨p,hp,emitted_trace p,rfl,emitted_det p,populations_nonnegative hp⟩

theorem physical_limits :
    (bell (triplet s3),s3,s3/2) ∈ closure (singulars conditioned) ∧
    (bell (axial (s4,0)),s4,s4/2) ∈ closure conditioned ∧
    (bell (triplet s3),s3,s3/2) ∈ closure (singulars deterministic) ∧
    (bell (axial (s4,0)),s4,s4/2) ∈ closure deterministic := by
  have mono {S T : Set Output} (h : S ⊆ T) : singulars S ⊆ singulars T :=
    fun _ e => ⟨h e.1,e.2⟩
  obtain ⟨a,b,c,d⟩ := achievable_limits
  exact ⟨closure_mono (mono conditioned_inclusion) a,closure_mono conditioned_inclusion b,
    closure_mono (mono deterministic_inclusion) c,closure_mono deterministic_inclusion d⟩

/-- The remaining upper hypothesis is the normal-form reduction for the
ambient class of protocols. The lower inclusion refers directly to
binary instruments and the single physical bare channel. -/
theorem physical_suprema {S : Set Output}
    (upper : ∀ u ∈ S, Mixture u.1 u.2.1 u.2.2)
    (allowed : conditioned ⊆ S ∨ deterministic ⊆ S) :
    IsLUB (concValues (singulars S)) s3 ∧ IsLUB (negValues (singulars S)) (s3/2) ∧
    IsLUB (concValues S) s4 ∧ IsLUB (negValues S) (s4/2) :=
  operational_suprema upper
    (allowed.imp (conditioned_inclusion.trans ·) (deterministic_inclusion.trans ·))

end Mediation.Herald
