import Mediation.HeraldRun

/-! Completing a successful local contraction to a binary instrument.
Each pair of such local instruments is trace preserving after the four
classical outcomes are summed. -/

noncomputable section
namespace Mediation.Herald
open Mediation.Spin Matrix
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

abbrev Basis := Fin 2 × Fin 2
abbrev Native := Matrix Basis Basis ℂ

def conjugate (A ρ : Native) := A * ρ * Aᴴ
def localPair (F G : Local) := conjugate (F ⊗ₖ G)

theorem completion {F : Local} (h : valid F) : ∃ J : Local, Fᴴ*F+Jᴴ*J=1 := by
  obtain ⟨J,e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (sub_nonneg.mpr (show Fᴴ*F ≤ 1 from h))
  rw [Matrix.star_eq_conjTranspose] at e
  exact ⟨J,by rw [← e,add_sub_cancel]⟩

theorem instrument {F G : Local} (hf : valid F) (hg : valid G) :
    ∃ (A B : Bool → Local), A true = F ∧ B true = G ∧
      (∑ i, (A i)ᴴ * A i) = 1 ∧ (∑ j, (B j)ᴴ * B j) = 1 ∧
      ∀ ρ : Native, (∑ i, ∑ j, (localPair (A i) (B j) ρ).trace) = ρ.trace := by
  obtain ⟨J,a⟩ := completion hf
  obtain ⟨K,b⟩ := completion hg
  let A (i : Bool) := if i then F else J
  let B (i : Bool) := if i then G else K
  refine ⟨A,B,rfl,rfl,by simpa [A,add_comm] using a,by simpa [B,add_comm] using b,?_⟩
  intro ρ
  have t (P Q : Local) :
      (localPair P Q ρ).trace = (((Pᴴ*P) ⊗ₖ (Qᴴ*Q)) * ρ).trace := by
    rw [localPair,conjugate,Matrix.trace_mul_comm,Matrix.conjTranspose_kronecker,
      ← mul_assoc,← Matrix.mul_kronecker_mul]
  have e : ((Fᴴ*F+Jᴴ*J) ⊗ₖ (Gᴴ*G+Kᴴ*K)) = (1:Native) := by
    rw [a,b,Matrix.one_kronecker_one]
  have r := congrArg (fun M => (M*ρ).trace) e
  simp only [Matrix.add_kronecker,Matrix.kronecker_add,add_mul,Matrix.trace_add,one_mul] at r
  simp only [Fintype.sum_bool,A,B,ite_true,Bool.false_eq_true,ite_false,t]
  exact (add_add_add_comm _ _ _ _).trans r

theorem local_pos (F G : Local) {ρ : Native} (h : ρ.PosSemidef) :
    (localPair F G ρ).PosSemidef := h.mul_mul_conjTranspose_same _

end Mediation.Herald
