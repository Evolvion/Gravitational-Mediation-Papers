import Mediation.InfiniteField

/-! Derive the one-site hypothesis from the actual two-probe protocol.
The field starts in any positive state functional, the probes independently
in two arbitrary positive matrices. Either laboratory may supply the
commuting relatives. The other control alphabet is unrestricted. -/

noncomputable section
namespace Mediation.Field
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1600000
variable {α β A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- Entrywise partial trace of controlled operations, B followed by A. -/
def pairOutput (φ : A →ₗ[ℂ] ℂ) (U : α → A) (V : β → A) (ω : Sq α) (η : Sq β) :
    Pair α β :=
  Matrix.of fun p q => ω p.1 q.1 * η p.2 q.2 *
    φ (star (U q.1 * V q.2) * (U p.1 * V p.2))

variable [Fintype β]

/-- The state on Bob and field immediately after Bob acts. -/
def afterRemote (φ : A →ₗ[ℂ] ℂ) (V : β → A) (η : Sq β) :
    Matrix β β A →ₗ[ℂ] ℂ where
  toFun X := ∑ b, ∑ d, η b d * φ (star (V d) * X d b * V b)
  map_add' X Y := by
    simp only [Matrix.add_apply,mul_add,add_mul,map_add,Finset.sum_add_distrib]
  map_smul' t X := by
    simp only [Matrix.smul_apply,mul_smul_comm,smul_mul_assoc,map_smul,
      Finset.smul_sum,RingHom.id_apply]

theorem remote_entry [DecidableEq β] (φ : A →ₗ[ℂ] ℂ) (V : β → A) (η : Sq β)
    (b d : β) (Y : A) :
    afterRemote φ V η (Matrix.single d b Y) = η b d * φ (star (V d) * Y * V b) := by
  simp [afterRemote,Matrix.single_apply,ite_and,ite_mul,apply_ite]

theorem remote_output [DecidableEq β] (φ : A →ₗ[ℂ] ℂ) (U : α → A) (V : β → A)
    (ω : Sq α) (η : Sq β) :
    pairOutput φ U V ω η = observed (afterRemote φ V η) U ω := by
  ext p q
  simp only [pairOutput,observed,Matrix.of_apply,remote_entry,star_mul,mul_assoc]

variable [StarModule ℂ A]

theorem remote_positive {φ : A →ₗ[ℂ] ℂ} (hφ : ∀ X, 0 ≤ φ (star X * X))
    (V : β → A) {η : Sq β} (hη : η.PosSemidef) :
    JointPositive (afterRemote φ V η) := by
  intro Z
  obtain ⟨m,v,hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hη
  let L (i : Fin m) (r : β) := ∑ b, v i b • (Z r b * V b)
  have he : afterRemote φ V η (star Z * Z) =
      ∑ i, ∑ r, φ (star (L i r) * L i r) := by
    change (∑ b, ∑ d, η b d * φ (star (V d) * (star Z * Z) d b * V b)) = _
    rw [hv]
    simp only [Matrix.sum_apply,Finset.sum_mul]
    conv_lhs =>
      arg 2
      ext b
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Finset.mul_sum,Finset.sum_mul,map_sum]
    conv_lhs =>
      arg 2
      ext b
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    unfold L
    rw [star_sum,Finset.mul_sum,map_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_mul,map_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [Matrix.vecMulVec_apply,Pi.star_apply,star_smul,star_mul,
      smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    simp only [mul_assoc]
    ring
  rw [he]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hφ _

variable [Fintype α]

theorem pair_left {φ : A →ₗ[ℂ] ℂ} (hφ : ∀ X, 0 ≤ φ (star X * X))
    {ω : Sq α} {η : Sq β} (hω : ω.PosSemidef) (hη : η.PosSemidef)
    {U : α → A} (V : β → A) (hu : ∀ a, star (U a) * U a = 1)
    {W : A} (hW : W * star W = 1)
    (hc : ∀ a c, Commute (star W * U a) (star W * U c)) :
    Separable (pairOutput φ U V ω η) := by
  classical
  rw [remote_output]
  exact algebra_separable (remote_positive hφ V hη) hω hu hW hc

omit [StarModule ℂ A] in
theorem pair_trace (φ : A →ₗ[ℂ] ℂ) {U : α → A} {V : β → A} (ω : Sq α) (η : Sq β)
    (hu : ∀ a, star (U a) * U a = 1) (hv : ∀ b, star (V b) * V b = 1) :
    (pairOutput φ U V ω η).trace = ω.trace * η.trace * φ 1 := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,pairOutput,Matrix.of_apply,
    star_mul,mul_assoc,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [← mul_assoc (star (U a)),hu,one_mul,hv]

theorem pair_right {φ : A →ₗ[ℂ] ℂ} (hφ : ∀ X, 0 ≤ φ (star X * X))
    {ω : Sq α} {η : Sq β} (hω : ω.PosSemidef) (hη : η.PosSemidef)
    {U : α → A} {V : β → A} (hv : ∀ b, star (V b) * V b = 1)
    (hcross : ∀ a b, Commute (U a) (V b)) {W : A} (hW : W * star W = 1)
    (hc : ∀ b d, Commute (star W * V b) (star W * V d)) :
    Separable (pairOutput φ U V ω η) := by
  obtain ⟨n,X,Y,hx,hy,he⟩ := pair_left hφ hη hω U hv hW hc
  refine ⟨n,Y,X,hy,hx,?_⟩
  intro a b c d
  have hh : pairOutput φ U V ω η (a,b) (c,d) = pairOutput φ V U η ω (b,a) (d,c) := by
    simp only [pairOutput,Matrix.of_apply,(hcross a b).eq,(hcross c d).eq]
    rw [mul_comm (ω a c)]
  rw [hh,he]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Mediation.Field
