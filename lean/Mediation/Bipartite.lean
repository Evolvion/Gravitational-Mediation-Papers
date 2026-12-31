import Mediation.Schur

/-! Common finite-dimensional definitions for Papers I and III. A
separable input has positive partial transpose on the entire second lab. -/

noncomputable section
namespace Mediation.Field
open scoped ComplexOrder Matrix Kronecker
open Matrix
variable {α β : Type*}

abbrev Sq (ι : Type*) := Matrix ι ι ℂ
abbrev Pair (ι κ : Type*) := Sq (ι × κ)

/-- Unnormalized finite separable cone. Probabilities are absorbed into
the positive factors. Normalizations and zero branches need no division. -/
def Separable (ρ : Pair α β) : Prop :=
  ∃ (n : ℕ) (X : Fin n → Sq α) (Y : Fin n → Sq β),
    (∀ i, (X i).PosSemidef) ∧ (∀ i, (Y i).PosSemidef) ∧
    ∀ a b c d, ρ (a,b) (c,d) = ∑ i, X i a c * Y i b d

def transposeB (ρ : Pair α β) : Pair α β :=
  Matrix.of fun s t => ρ (s.1,t.2) (t.1,s.2)

variable [Fintype α] [Fintype β]

theorem ppt {ρ : Pair α β} (hs : Separable ρ) : (transposeB ρ).PosSemidef := by
  obtain ⟨n,X,Y,hx,hy,he⟩ := hs
  have eq : transposeB ρ = ∑ i, X i ⊗ₖ (Y i)ᵀ := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [transposeB,of_apply,he,Matrix.sum_apply,kronecker_apply,transpose_apply]
  rw [eq]
  exact posSemidef_sum _ fun i _ => (hx i).kronecker (hy i).transpose

def scale (α β : Type*) [Fintype α] [Fintype β] : ℝ :=
  (Fintype.card (α × β) : ℝ)⁻¹

def uniform (α β : Type*) [Fintype α] [Fintype β] : Pair α β :=
  Matrix.of fun _ _ => (scale α β : ℂ)

theorem uniform_product : Separable (uniform α β) := by
  have hc : 0 ≤ scale α β := by unfold scale; positivity
  refine ⟨1,fun _ => scale α β • (Matrix.of fun _ _ : α => (1:ℂ)),
    fun _ => Matrix.of fun _ _ : β => (1:ℂ), fun _ => Kernel.ones_positive.smul hc,
    fun _ => Kernel.ones_positive, ?_⟩
  intro a b c d
  simp [uniform,Complex.real_smul]

theorem uniform_state [Nonempty α] [Nonempty β] :
    (uniform α β).PosSemidef ∧ (uniform α β).trace = 1 := by
  constructor
  · exact ppt (uniform_product (α:=α) (β:=β))
  · simp [trace,uniform,scale]
    field_simp

end Mediation.Field
