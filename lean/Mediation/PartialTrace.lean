import Mediation.Bipartite
import Mediation.JointPhases
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Paper III, positive factors in the separable cone. The field and the
remote system can start in a completely general joint positive matrix.
The global input factorization here is between Alice and that joint system. -/

noncomputable section
namespace Mediation.Field
open scoped InnerProductSpace ComplexConjugate ComplexOrder Matrix
open Module
set_option maxHeartbeats 2300000

variable {α β κ : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def reduced (U : α → UnitaryOp E) (ω : Matrix α α ℂ) (σ : β → β → End ℂ E) :
    Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun p q => ω p.1 q.1 *
    LinearMap.trace ℂ E (op (U p.1) * σ p.2 q.2 * op (U q.1).symm)

def slice (σ : β → β → End ℂ E) (x : E) : Matrix β β ℂ :=
  Matrix.of fun b d => ⟪x, σ b d x⟫_ℂ

variable [Fintype κ]

def blocks (e : OrthonormalBasis κ ℂ E) (σ : β → β → End ℂ E) :
    Matrix (β × κ) (β × κ) ℂ :=
  Matrix.of fun p q => ⟪e p.2, σ p.1 q.1 (e q.2)⟫_ℂ

/-- Compress the joint positive matrix with one arbitrary field vector.
The field basis used to express positivity is independent of that vector. -/
theorem slice_positive [Fintype β] (e : OrthonormalBasis κ ℂ E) {σ : β → β → End ℂ E}
    (hs : (blocks e σ).PosSemidef) (x : E) : (slice σ x).PosSemidef := by
  classical
  let B : Matrix (β × κ) β ℂ := Matrix.of fun p b =>
    if p.1 = b then e.repr x p.2 else 0
  have he : Bᴴ * blocks e σ * B = slice σ x := by
    ext b d
    have form : ⟪x, σ b d x⟫_ℂ =
        ∑ j, ∑ i, (conj (e.repr x i) * ⟪e i, σ b d (e j)⟫_ℂ) * e.repr x j := by
      conv_lhs => rw [← e.sum_repr x]
      rw [map_sum, inner_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, inner_smul_right, sum_inner, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [inner_smul_left]
      ring
    simp [B, blocks, slice, Matrix.mul_apply,Fintype.sum_prod_type,apply_ite,ite_mul, Finset.sum_mul]
    exact form.symm
  rw [← he]
  exact hs.conjTranspose_mul_mul_same B

variable [Fintype α] [DecidableEq α]

def shifted (ω : Matrix α α ℂ) (z : α → ℂ) : Matrix α α ℂ :=
  (Matrix.diagonal (fun a => conj (z a))) * ω * (Matrix.diagonal (fun a => conj (z a)))ᴴ

theorem shifted_positive {ω : Matrix α α ℂ} (h : ω.PosSemidef) (z : α → ℂ) :
    (shifted ω z).PosSemidef :=
  h.mul_mul_conjTranspose_same _

theorem shifted_entry (ω : Matrix α α ℂ) (z : α → ℂ) (a c : α) :
    shifted ω z a c = conj (z a) * ω a c * z c := by
  rw [shifted, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp

/-- Compute the genuine operator trace in the rotated eigenbasis. The
common left unitary W cancels. No normalization is hidden in the sum. -/
theorem trace_expansion (U : α → UnitaryOp E) (W : UnitaryOp E)
    (e : OrthonormalBasis κ ℂ E) (z : κ → α → ℂ)
    (he : ∀ i a, (U a).symm (W (e i)) = z i a • e i)
    (ω : Matrix α α ℂ) (σ : β → β → End ℂ E) (a : α) (b : β) (c : α) (d : β) :
    reduced U ω σ (a,b) (c,d) = ∑ i, shifted ω (z i) a c * slice σ (e i) b d := by
  rw [reduced, Matrix.of_apply, LinearMap.trace_eq_sum_inner _ (e.map W), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [OrthonormalBasis.map_apply,shifted_entry,slice,Matrix.of_apply]
  change ω a c * ⟪W (e i), U a (σ b d ((U c).symm (W (e i))))⟫_ℂ = _
  have flip (u v : E) : ⟪(U a).symm u,v⟫_ℂ = ⟪u,U a v⟫_ℂ :=
    (U a).symm.inner_map_eq_flip u v
  rw [← flip, he, he, map_smul, inner_smul_left, inner_smul_right]
  ring

end Mediation.Field
