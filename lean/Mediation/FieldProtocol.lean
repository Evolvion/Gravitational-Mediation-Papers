import Mediation.TwoProbes

/-! The two controlled interactions on an arbitrary Hilbert space.
The decoders are independent positive linear maps, so the result
also applies to local filtering with the success weights retained. -/

noncomputable section
namespace Mediation.Field
open scoped ComplexOrder InnerProductSpace
set_option maxHeartbeats 1300000
variable {α β E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Every input vector induces a positive functional. -/
def pureFunctional (x : E) : (E →L[ℂ] E) →ₗ[ℂ] ℂ where
  toFun T := ⟪x,T x⟫_ℂ
  map_add' _ _ := by simp [inner_add_right]
  map_smul' _ _ := by simp [inner_smul_right]

theorem pure_positive (x : E) (T : E →L[ℂ] E) :
    0 ≤ pureFunctional x (star T * T) := by
  change 0 ≤ ⟪x,star T (T x)⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,RCLike.ofReal_nonneg]
  exact sq_nonneg _

def controlled (φ : (E →L[ℂ] E) →ₗ[ℂ] ℂ) (U : α → UnitaryOp E) (V : β → UnitaryOp E)
    (ω : Sq α) (η : Sq β) : Pair α β :=
  pairOutput φ (fun i => bounded (U i)) (fun j => bounded (V j)) ω η

/-- On a pure input the entries are precisely the overlaps of the
two propagated field vectors, weighted by the two initial probe states. -/
theorem controlled_pure (x : E) (U : α → UnitaryOp E) (V : β → UnitaryOp E)
    (ω : Sq α) (η : Sq β) (a c : α) (b d : β) :
    controlled (pureFunctional x) U V ω η (a,b) (c,d) =
      ω a c * η b d * ⟪U c (V d x),U a (V b x)⟫_ℂ := by
  let T := bounded (U c) * bounded (V d)
  let S := bounded (U a) * bounded (V b)
  change ω a c * η b d * ⟪x,star T (S x)⟫_ℂ = _
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem relative_bounded {U : α → UnitaryOp E} {W : UnitaryOp E}
    (hc : ∀ a c, Commute (op (relative W (U a))) (op (relative W (U c)))) (a c : α) :
    Commute (star (bounded W) * bounded (U a)) (star (bounded W) * bounded (U c)) := by
  rw [ContinuousLinearMap.star_eq_adjoint,W.adjoint_eq_symm]
  unfold Commute SemiconjBy
  ext x
  exact LinearMap.congr_fun (hc a c).eq x

variable [Fintype α] [Fintype β]

theorem controlled_trace {φ : (E →L[ℂ] E) →ₗ[ℂ] ℂ} (hφ : φ 1 = 1)
    (U : α → UnitaryOp E) (V : β → UnitaryOp E)
    {ω : Sq α} {η : Sq β} (hw : ω.trace = 1) (he : η.trace = 1) :
    (controlled φ U V ω η).trace = 1 := by
  rw [controlled,pair_trace φ ω η (fun a => (bounded_unitary (U a)).1)
    (fun b => (bounded_unitary (V b)).1),hw,he,hφ,one_mul,one_mul]

/-- Paper III, Theorem 1. Commuting relative operations at either site.
Only the probe spaces are restricted to be finite-dimensional. -/
theorem field_obstruction {φ : (E →L[ℂ] E) →ₗ[ℂ] ℂ} (hφ : ∀ X, 0 ≤ φ (star X * X))
    {ω : Sq α} {η : Sq β} (hw : ω.PosSemidef) (he : η.PosSemidef)
    {U : α → UnitaryOp E} {V : β → UnitaryOp E}
    (hcross : ∀ a b, Commute (op (U a)) (op (V b)))
    (hs : (∃ W : UnitaryOp E, ∀ a c, Commute (op (relative W (U a))) (op (relative W (U c)))) ∨
      (∃ W : UnitaryOp E, ∀ b d, Commute (op (relative W (V b))) (op (relative W (V d))))) :
    Separable (controlled φ U V ω η) := by
  rcases hs with ⟨W,hW⟩ | ⟨W,hW⟩
  · exact pair_left hφ hw he _ (fun i => (bounded_unitary (U i)).1)
      (bounded_unitary W).2 (relative_bounded hW)
  · apply pair_right hφ hw he (fun i => (bounded_unitary (V i)).1) _
      (bounded_unitary W).2 (relative_bounded hW)
    intro a b
    unfold Commute SemiconjBy
    ext x
    exact LinearMap.congr_fun (hcross a b).eq x

/-- Already when the binary site acts last, no cross-site commutation
is needed. No phase-basis hypothesis is imposed. -/
theorem controlled_binary {φ : (E →L[ℂ] E) →ₗ[ℂ] ℂ} (hφ : ∀ X, 0 ≤ φ (star X * X))
    {ω : Sq α} {η : Sq β} (hw : ω.PosSemidef) (he : η.PosSemidef)
    (U : Bool → UnitaryOp E) (branch : α → Bool) (V : β → UnitaryOp E) :
    Separable (controlled φ (fun a => U (branch a)) V ω η) :=
  pair_left hφ hw he _ (fun i => (bounded_unitary (U (branch i))).1)
    (bounded_unitary (U false)).2
    (relative_bounded (U:=fun i => U (branch i)) (W:=U false)
      (fun a c => two_relatives U (branch a) (branch c)))

end Mediation.Field
