import Mediation.Geometry
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Paper III, finite-dimensional joint spectral reduction. A commuting
family of unitaries has one orthonormal basis of phase vectors. Only the
field is assumed finite-dimensional. No basis is supplied as a hypothesis. -/

noncomputable section
namespace Mediation.Field
open scoped InnerProductSpace ComplexConjugate
open Module
set_option maxHeartbeats 2400000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
abbrev UnitaryOp (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] :=
  F ≃ₗᵢ[ℂ] F

def op (U : UnitaryOp E) : End ℂ E := U.toLinearEquiv.toLinearMap

theorem inverse_commutes {U V : UnitaryOp E} (h : Commute (op U) (op V)) :
    Commute (op U.symm) (op V) := by
  show op U.symm * op V = op V * op U.symm
  ext x
  change U.symm (V x) = V (U.symm x)
  have he : U (V (U.symm x)) = V (U (U.symm x)) :=
    LinearMap.congr_fun h.eq (U.symm x)
  apply U.injective
  simp only [U.apply_symm_apply] at he ⊢
  exact he.symm

def component (U : UnitaryOp E) (b : Bool) : End ℂ E :=
  if b then Complex.I • (op U - op U.symm) else op U + op U.symm

theorem symmetric (U : UnitaryOp E) (b : Bool) : (component U b).IsSymmetric := by
  intro x y
  have he : ⟪U x,y⟫_ℂ = ⟪x,U.symm y⟫_ℂ := U.inner_map_eq_flip x y
  have hf : ⟪U.symm x,y⟫_ℂ = ⟪x,U y⟫_ℂ := U.symm.inner_map_eq_flip x y
  cases b
  · change ⟪U x + U.symm x,y⟫_ℂ = ⟪x,U y + U.symm y⟫_ℂ
    rw [inner_add_left,inner_add_right,he,hf,add_comm]
  · change ⟪Complex.I • (U x - U.symm x),y⟫_ℂ = ⟪x,Complex.I • (U y - U.symm y)⟫_ℂ
    rw [inner_smul_left,inner_smul_right,inner_sub_left,inner_sub_right,he,hf,Complex.conj_I]
    ring

theorem component_commutes {U V : UnitaryOp E} (h : Commute (op U) (op V)) (b c : Bool) :
    Commute (component U b) (component V c) := by
  have h1 := inverse_commutes h
  have h2 := (inverse_commutes h.symm).symm
  have h3 := inverse_commutes h2
  cases b <;> cases c
  · exact (h.add_right h2).add_left (h1.add_right h3)
  · exact ((h.sub_right h2).add_left (h1.sub_right h3)).smul_right Complex.I
  · exact ((h.add_right h2).sub_left (h1.add_right h3)).smul_left Complex.I
  · exact (((h.sub_right h2).sub_left (h1.sub_right h3)).smul_left Complex.I).smul_right Complex.I

theorem assemble {U : UnitaryOp E} {x : E} {a b : ℂ}
    (h : component U false x = a • x) (g : component U true x = b • x) :
    U x = ((a - Complex.I*b)/2) • x := by
  change U x + U.symm x = a • x at h
  change Complex.I • (U x - U.symm x) = b • x at g
  have eq : (2:ℂ) • U x = (a - Complex.I*b) • x := by
    rw [sub_smul, mul_smul, ← h, ← g, smul_smul, Complex.I_mul_I, neg_one_smul,
      two_smul]
    abel
  apply smul_right_injective E (show (2:ℂ) ≠ 0 by norm_num)
  dsimp only
  rw [eq, smul_smul, mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]

variable [FiniteDimensional ℂ E] {ι : Type*}

/-- Discard zero joint eigenspaces before indexing the subordinate basis.
This works even when the original family has infinitely many labels. -/
theorem symmetric_basis (T : ι → End ℂ E) (hs : ∀ i, (T i).IsSymmetric)
    (hc : ∀ i j, Commute (T i) (T j)) :
    ∃ (e : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E) (χ : Fin (finrank ℂ E) → ι → ℂ),
      ∀ a i, T i (e a) = χ a i • e a := by
  classical
  let W (χ : ι → ℂ) := ⨅ i, End.eigenspace (T i) (χ i)
  have ho : OrthogonalFamily ℂ (fun χ => W χ) (fun χ => (W χ).subtypeₗᵢ) :=
    LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hs
  let J := {χ // W χ ≠ ⊥}
  let : Fintype J := ho.independent.fintypeNeBotOfFiniteDimensional
  have ho' : OrthogonalFamily ℂ (fun j : J => W j.val) (fun j => (W j.val).subtypeₗᵢ) :=
    ho.comp Subtype.coe_injective
  have top : (⨆ j : J, W j.val) = ⊤ := by
    rw [iSup_ne_bot_subtype]
    exact LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hs (fun i j _ => hc i j)
  have hi := ho'.isInternal_iff.mpr (by rw [top,Submodule.top_orthogonal_eq_bot])
  let e := hi.subordinateOrthonormalBasis rfl ho'
  let χ (a : Fin (finrank ℂ E)) := (hi.subordinateOrthonormalBasisIndex rfl a ho').val
  refine ⟨e,χ,?_⟩
  intro a i
  have hm : e a ∈ W (χ a) := hi.subordinateOrthonormalBasis_subordinate rfl a ho'
  exact End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hm i)

theorem phase_basis (U : ι → UnitaryOp E) (hc : ∀ i j, Commute (op (U i)) (op (U j))) :
    ∃ (e : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E) (z : Fin (finrank ℂ E) → ι → ℂ),
      (∀ a i, U i (e a) = z a i • e a) ∧ (∀ a i, ‖z a i‖ = 1) := by
  let T (p : ι × Bool) := component (U p.1) p.2
  obtain ⟨e,χ,h⟩ := symmetric_basis T (fun p => symmetric _ _)
    (fun p q => component_commutes (hc _ _) _ _)
  let z (a : Fin (finrank ℂ E)) (i : ι) := (χ a (i,false) - Complex.I*χ a (i,true))/2
  have he (a) (i) : U i (e a) = z a i • e a :=
    assemble (h a (i,false)) (h a (i,true))
  refine ⟨e,z,he,?_⟩
  intro a i
  have H := congrArg norm (he a i)
  rw [LinearIsometryEquiv.norm_map,norm_smul,e.orthonormal.norm_eq_one, mul_one] at H
  exact H.symm

end Mediation.Field
