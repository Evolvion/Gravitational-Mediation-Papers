import Mediation.BoxLimit

/-! Paper III, Theorem 1 in an arbitrary complex Hilbert space.
Only the dimensions of the retained probes are finite. The remote
system can have arbitrary prior correlations with the field. -/

noncomputable section
namespace Mediation.Field
open scoped ComplexOrder InnerProductSpace
set_option maxHeartbeats 1300000
variable {α β A : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- Passing to relative operations removes the common left factor.
This algebraic statement applies even to non-normal positive functionals. -/
theorem algebra_separable [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {φ : Matrix β β A →ₗ[ℂ] ℂ} (hφ : JointPositive φ)
    {U : α → A} {ω : Sq α} (hw : ω.PosSemidef)
    (hu : ∀ a, star (U a) * U a = 1) {W : A} (hW : W * star W = 1)
    (hc : ∀ a c, Commute (star W * U a) (star W * U c)) :
    Separable (observed φ U ω) := by
  classical
  rw [← common_left φ U hW]
  apply Box.commuting_isometries hφ hw _ hc
  intro a
  rw [star_mul,star_star,mul_assoc,← mul_assoc W,hW,one_mul,hu]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

abbrev bounded (U : UnitaryOp E) : E →L[ℂ] E := U

theorem bounded_unitary (U : UnitaryOp E) :
    star (bounded U) * bounded U = 1 ∧ bounded U * star (bounded U) = 1 := by
  rw [ContinuousLinearMap.star_eq_adjoint,U.adjoint_eq_symm]
  constructor
  · ext x
    exact U.symm_apply_apply x
  · ext x
    exact U.apply_symm_apply x

/-- The measured output is defined on elementary observables of the
two probes. The field dimension is unrestricted. -/
def fieldOutput (φ : Matrix β β (E →L[ℂ] E) →ₗ[ℂ] ℂ)
    (U : α → UnitaryOp E) (ω : Sq α) : Pair α β :=
  observed φ (fun i => bounded (U i)) ω

theorem field_separable (U : α → UnitaryOp E) (W : UnitaryOp E)
    (hc : ∀ a c, Commute (op (relative W (U a))) (op (relative W (U c))))
    {φ : Matrix β β (E →L[ℂ] E) →ₗ[ℂ] ℂ} (hφ : JointPositive φ)
    {ω : Sq α} (hw : ω.PosSemidef) :
    Separable (fieldOutput φ U ω) := by
  apply algebra_separable hφ hw (fun i => (bounded_unitary (U i)).1) (bounded_unitary W).2
  intro a c
  rw [ContinuousLinearMap.star_eq_adjoint,W.adjoint_eq_symm]
  unfold Commute SemiconjBy
  ext x
  exact LinearMap.congr_fun (hc a c).eq x

/-- The binary conclusion imposes no commutation hypothesis on the
two original unitaries. Labels may include arbitrary local references. -/
theorem field_binary (U : Bool → UnitaryOp E) (branch : α → Bool)
    {φ : Matrix β β (E →L[ℂ] E) →ₗ[ℂ] ℂ} (hφ : JointPositive φ)
    {ω : Sq α} (hw : ω.PosSemidef) :
    Separable (fieldOutput φ (fun a => U (branch a)) ω) :=
  field_separable _ (U false) (fun a c => two_relatives U (branch a) (branch c)) hφ hw

/-- Arbitrary positive local decodings, including subnormalized outputs. -/
theorem field_binary_no_excess (U : Bool → UnitaryOp E) (branch : α → Bool)
    {φ : Matrix β β (E →L[ℂ] E) →ₗ[ℂ] ℂ} (hφ : JointPositive φ)
    {ω : Sq α} (hw : ω.PosSemidef)
    (F : Sq α →ₗ[ℂ] Sq Bit) (G : Sq β →ₗ[ℂ] Sq Bit)
    (hf : ∀ X, X.PosSemidef → (F X).PosSemidef)
    (hg : ∀ Y, Y.PosSemidef → (G Y).PosSemidef) {z : ℂ} (hz : ‖z‖ = 1) :
    excess (localMap F G (fieldOutput φ (fun a => U (branch a)) ω)) z ≤ 0 :=
  no_excess (local_preservation F G hf hg (field_binary U branch hφ hw)) hz

end Mediation.Field
