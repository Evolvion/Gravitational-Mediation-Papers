import Mediation.PartialTrace

/-! Paper III, Theorem 1 for finite-dimensional fields. The input labels can
include arbitrary local references. The initial local probe is independent
of a joint field and remote-system state expressed in any basis. -/

noncomputable section
namespace Mediation.Field
open scoped ComplexOrder
open Module

variable {α β κ : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- W†U, where W is a common reference branch. -/
def relative (W U : UnitaryOp E) : UnitaryOp E := U.trans W.symm

theorem relative_self (W : UnitaryOp E) : op (relative W W) = 1 := by
  ext x
  exact W.symm_apply_apply x

/-- Crucially, the original two unitaries need not commute. -/
theorem two_relatives (U : Bool → UnitaryOp E) (i j : Bool) :
    Commute (op (relative (U false) (U i))) (op (relative (U false) (U j))) := by
  cases i <;> cases j
  · exact Commute.refl _
  · rw [relative_self]; exact Commute.one_left _
  · rw [relative_self]; exact Commute.one_right _
  · exact Commute.refl _

variable [Fintype α] [Fintype β] [Fintype κ] [FiniteDimensional ℂ E]

/-- The measured state is an explicit sum of positive products, one for
each joint phase vector. The proof works in any finite dimension. -/
theorem commuting_separable (U : α → UnitaryOp E) (W : UnitaryOp E)
    (hc : ∀ a c, Commute (op (relative W (U a))) (op (relative W (U c))))
    (e : OrthonormalBasis κ ℂ E) {ω : Matrix α α ℂ} {σ : β → β → End ℂ E}
    (hw : ω.PosSemidef) (hs : (blocks e σ).PosSemidef) :
    Separable (reduced U ω σ) := by
  classical
  let V (a : α) := (relative W (U a)).symm
  have hh (a c) : Commute (op (V a)) (op (V c)) :=
    (inverse_commutes (inverse_commutes (hc a c)).symm).symm
  obtain ⟨f,z,hf,_⟩ := phase_basis V hh
  have he (i a) : (U a).symm (W (f i)) = z i a • f i := hf i a
  exact ⟨finrank ℂ E, fun i => shifted ω (z i), fun i => slice σ (f i),
    fun i => shifted_positive hw (z i), fun i => slice_positive e hs (f i),
    trace_expansion U W f z he ω σ⟩

/-- At most two distinct choices at one site, even when many local labels
share each choice. There is no assumption on a remote control alphabet. -/
theorem binary_separable (U : Bool → UnitaryOp E) (branch : α → Bool)
    (e : OrthonormalBasis κ ℂ E) {ω : Matrix α α ℂ} {σ : β → β → End ℂ E}
    (hw : ω.PosSemidef) (hs : (blocks e σ).PosSemidef) :
    Separable (reduced (fun a => U (branch a)) ω σ) :=
  commuting_separable _ (U false) (fun a c => two_relatives U (branch a) (branch c)) e hw hs

end Mediation.Field
