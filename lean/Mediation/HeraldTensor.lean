import Mediation.HeraldInstrument

/-! Reconstruction of the two-qubit Hermitian operator from all sixteen
real Pauli coordinates, with trace and arbitrary product filter actions. -/

noncomputable section
namespace Mediation.Herald
open Mediation.Spin Matrix
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

def sigma (i : Fin 4) := encode (Pi.single i (1:ℝ))

theorem encode_sum (x : Quad) : ∑ i, x i • sigma i = encode x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four,sigma,encode,Pi.single_apply,Complex.real_smul] <;> ring

def tensorMap : RealMap →ₗ[ℝ] Native where
  toFun Z := (1/4:ℝ) • ∑ i, ∑ j, Z i j • (sigma i ⊗ₖ sigma j)
  map_add' X Y := by simp only [Matrix.add_apply,add_smul,Finset.sum_add_distrib,smul_add]
  map_smul' c X := by
    simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,← smul_smul,← Finset.smul_sum]
    rw [smul_comm c]

theorem tensor_product (x y : Quad) :
    tensorMap (vecMulVec x y) = (1/4:ℝ) • (encode x ⊗ₖ encode y) := by
  rw [← encode_sum x,← encode_sum y]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [tensorMap,LinearMap.coe_mk,AddHom.coe_mk,Matrix.smul_apply,
    Matrix.sum_apply,kronecker_apply,vecMulVec_apply,Complex.real_smul,Complex.ofReal_mul,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem product_induction {P : RealMap → Prop} (Z : RealMap)
    (zero : P 0) (add : ∀ X Y, P X → P Y → P (X+Y))
    (product : ∀ x y : Quad, P (vecMulVec x y)) : P Z := by
  refine Matrix.induction_on' Z zero add ?_
  intro i j z
  have e : Matrix.single i j z = vecMulVec (Pi.single i z) (Pi.single j (1:ℝ)) := by
    ext k l
    by_cases h : k=i <;> by_cases q : l=j <;>
      simp_all [vecMulVec,Pi.single_apply,eq_comm]
  rw [e]
  exact product _ _

theorem tensor_trace (Z : RealMap) : (tensorMap Z).trace = (Z 0 0:ℂ) := by
  apply product_induction Z
  · simp
  · intro X Y a b
    rw [map_add,trace_add,a,b,Matrix.add_apply,Complex.ofReal_add]
  intro x y
  rw [tensor_product,trace_smul,trace_kronecker]
  simp [encode,Matrix.trace,Fin.sum_univ_two,vecMulVec,Complex.real_smul]
  ring

theorem tensor_filter (F G : Local) (Z : RealMap) :
    tensorMap (transfer F * Z * (transfer G)ᵀ) = localPair F G (tensorMap Z) := by
  apply product_induction Z
  · simp [localPair,conjugate]
  · intro X Y a b
    rw [mul_add,add_mul,map_add,a,b,map_add]
    simp only [localPair,conjugate,mul_add,add_mul]
  intro x y
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_transpose,
    tensor_product,tensor_product,transfer_eq,transfer_eq,localPair,conjugate,
    Matrix.mul_smul,Matrix.smul_mul,conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]

theorem tensor_paired (F : Local) (Z : Grid) :
    tensorMap (Matrix.of (paired F Z)) = localPair F F (tensorMap (Matrix.of Z)) := by
  rw [paired_eq,transform,tensor_filter]

end Mediation.Herald
