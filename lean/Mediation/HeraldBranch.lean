import Mediation.HeraldKraus

/-! A branch on subnormalized two-qubit operators. Initial shared randomness,
complete binary local instruments, the physical interaction and unitary
randomization are the only primitives. The second index records the
probability of all rejected records. -/

noncomputable section
namespace Mediation.Herald
open Mediation.Spin Matrix
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

def toss (F : Local) (ρ : Native) := (1/2:ℝ) • (ρ + localPair F F ρ)

def misses (A B : Bool → Local) (ρ : Native) : ℝ :=
  (localPair (A true) (B false) ρ).trace.re + (localPair (A false) (B true) ρ).trace.re +
    (localPair (A false) (B false) ρ).trace.re

def preparePair (A B : Fin 4 → Local) := (1/4:ℝ) • ∑ i, A i ⊗ₖ B i

inductive Produced : Native → ℝ → Prop where
  | start {A B : Fin 4 → Local} (ha : ∀ i, (A i).PosSemidef ∧ (A i).trace = 1)
      (hb : ∀ i, (B i).PosSemidef ∧ (B i).trace = 1) :
      Produced (preparePair A B) 0
  | filter {ρ r} {A B : Bool → Local} (before : Produced ρ r)
      (ha : ∑ i, (A i)ᴴ * A i = 1) (hb : ∑ i, (B i)ᴴ * B i = 1) :
      Produced (localPair (A true) (B true) ρ) (r + misses A B ρ)
  | coin {ρ r} {F : Local} (before : Produced ρ r) (hf : Fᴴ * F = 1) :
      Produced (toss F ρ) r
  | wait {ρ r d} (before : Produced ρ r) (hd : 0 < d) :
      Produced (evolve d ρ) r

theorem pair_trace (F G : Local) (ρ : Native) :
    (localPair F G ρ).trace = (((Fᴴ*F) ⊗ₖ (Gᴴ*G)) * ρ).trace := by
  rw [localPair,conjugate,Matrix.trace_mul_comm,Matrix.conjTranspose_kronecker,
    ← mul_assoc,← Matrix.mul_kronecker_mul]

theorem unitary_trace {F : Local} (hf : Fᴴ * F = 1) (ρ : Native) :
    (toss F ρ).trace = ρ.trace := by
  rw [toss,trace_smul,trace_add,pair_trace,hf,Matrix.one_kronecker_one,one_mul,
    Complex.real_smul]
  push_cast
  ring

theorem total_trace {A B : Bool → Local} (ha : ∑ i, (A i)ᴴ * A i = 1)
    (hb : ∑ i, (B i)ᴴ * B i = 1) (ρ : Native) :
    (localPair (A true) (B true) ρ).trace.re + misses A B ρ = ρ.trace.re := by
  have e : (((∑ i, (A i)ᴴ * A i) ⊗ₖ (∑ i, (B i)ᴴ * B i)) * ρ).trace = ρ.trace := by
    rw [ha,hb,Matrix.one_kronecker_one,one_mul]
  simp only [Fintype.sum_bool,Matrix.add_kronecker,Matrix.kronecker_add,add_mul,
    Matrix.trace_add,← pair_trace] at e
  rw [← e]
  simp only [misses,Complex.add_re]
  ring

theorem Produced.balance {ρ r} (h : Produced ρ r) :
    ρ.PosSemidef ∧ 0 ≤ r ∧ ρ.trace.re + r = 1 := by
  induction h with
  | @start A B ha hb =>
    refine ⟨(Matrix.posSemidef_sum _ (fun i _ =>
      ((ha i).1.kronecker (hb i).1))).smul (by norm_num),le_rfl,?_⟩
    simp [preparePair,trace_smul,Matrix.trace_sum,Matrix.trace_kronecker,
      fun i => (ha i).2,fun i => (hb i).2,Complex.real_smul]
  | @filter ρ r A B _ ha hb ih =>
    refine ⟨local_pos _ _ ih.1,add_nonneg ih.2.1 ?_,?_⟩
    · have hpos (i j : Bool) : 0 ≤ (localPair (A i) (B j) ρ).trace.re :=
        (local_pos (A i) (B j) ih.1).trace_nonneg.1
      exact add_nonneg (add_nonneg (hpos _ _) (hpos _ _)) (hpos _ _)
    · linarith only [ih.2.2,total_trace ha hb ρ]
  | coin _ hf ih =>
    refine ⟨(ih.1.add (local_pos _ _ ih.1)).smul (by norm_num),ih.2.1,?_⟩
    rw [unitary_trace hf,ih.2.2]
  | wait _ hd ih =>
    exact ⟨evolve_pos hd.le ih.1,ih.2.1,by rw [evolve_trace,ih.2.2]⟩

def Possible (ρ : Native) : Prop := ∃ r, Produced ρ r

theorem Possible.filter {ρ : Native} (h : Possible ρ) {F G : Local}
    (hf : valid F) (hg : valid G) : Possible (localPair F G ρ) := by
  obtain ⟨_,r⟩ := h
  obtain ⟨A,B,rfl,rfl,ha,hb,_⟩ := instrument hf hg
  exact ⟨_,r.filter ha hb⟩

theorem Possible.toss {ρ : Native} (h : Possible ρ) {F : Local}
    (hf : Fᴴ * F = 1) : Possible (Herald.toss F ρ) := by
  obtain ⟨_,r⟩ := h
  exact ⟨_,r.coin hf⟩

theorem Possible.evolve {ρ : Native} (h : Possible ρ) {d : ℝ} (hd : 0 < d) :
    Possible (Herald.evolve d ρ) := by
  obtain ⟨_,r⟩ := h
  exact ⟨_,r.wait hd⟩

end Mediation.Herald
