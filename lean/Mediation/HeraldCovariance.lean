import Mediation.HeraldConjugate

/-! The two-site action is the tensor product of the one-site transfers.
The fused equation is covariant under equal product filters, with the
positive time rescaling r². -/

noncomputable section
namespace Mediation.Herald
open Mediation.Spin Matrix
set_option maxHeartbeats 4200000
set_option maxRecDepth 3500

def transform (M Z : RealMap) := M * Z * Mᵀ

def law (A B Z : RealMap) : RealMap :=
  (1/2:ℝ) • (A*(A*Z) + Z*Aᵀ*Aᵀ + (A*Z)*Aᵀ + (A*Z)*Aᵀ + (A*Z)*Bᵀ + (B*Z)*Aᵀ)

theorem law_rate (x u : Axis) (Z : Grid) :
    Matrix.of (applyRate x u Z) = law (KM x u) (LM x u) (Matrix.of Z) := by
  ext i j
  simp only [law,Matrix.smul_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,
    KM,LM,Matrix.of_apply,applyRate,Fin.sum_univ_four,smul_eq_mul]
  ring

theorem transform_left {A B M : RealMap} {r : ℝ} (h : A*M=r • (M*B)) (Z : RealMap) :
    A * transform M Z = r • transform M (B*Z) := by
  rw [transform,transform,← mul_assoc,← mul_assoc,h,Matrix.smul_mul,Matrix.smul_mul,
    mul_assoc M B Z]

theorem transform_right {A B M : RealMap} {r : ℝ} (h : A*M=r • (M*B)) (Z : RealMap) :
    transform M Z * Aᵀ = r • transform M (Z*Bᵀ) := by
  have t := congrArg Matrix.transpose h
  simp only [Matrix.transpose_mul,Matrix.transpose_smul] at t
  rw [transform,transform,mul_assoc (M*Z),t,Matrix.mul_smul]
  simp only [mul_assoc]

theorem transform_add (M Z W : RealMap) :
    transform M (Z+W) = transform M Z + transform M W := by
  rw [transform,transform,transform,mul_add,add_mul]

theorem transform_smul (M Z : RealMap) (r : ℝ) :
    transform M (r • Z) = r • transform M Z := by
  rw [transform,transform,Matrix.mul_smul,Matrix.smul_mul]

theorem law_covariance {A B C D M : RealMap} {r : ℝ}
    (h : A*M=r • (M*C)) (k : B*M=r • (M*D)) (Z : RealMap) :
    law A B (transform M Z) = r^2 • transform M (law C D Z) := by
  unfold law
  rw [transform_left h,transform_right h,transform_left k]
  simp only [Matrix.smul_mul,Matrix.mul_smul,transform_left h,transform_right h,
    transform_right k,transform_add,transform_smul,smul_add,smul_smul]
  rw [sq]
  simp only [mul_comm (r*r) (1/2),mul_assoc]

def productMap (F : Local) : Grid →ₗ[ℝ] Grid where
  toFun Z := transform (transfer F) (Matrix.of Z)
  map_add' X Y := transform_add (transfer F) (Matrix.of X) (Matrix.of Y)
  map_smul' c X := transform_smul (transfer F) (Matrix.of X) c

def paired (F : Local) := (productMap F).toContinuousLinearMap

theorem paired_eq (F : Local) (Z : Grid) :
    Matrix.of (paired F Z) = transform (transfer F) (Matrix.of Z) := rfl

theorem paired_mul (F G : Local) (Z : Grid) : paired (F*G) Z = paired F (paired G Z) := by
  change Matrix.of (paired (F*G) Z) = Matrix.of (paired F (paired G Z))
  rw [paired_eq,paired_eq,paired_eq,transfer_mul,transform,transform,transform,transpose_mul]
  simp only [mul_assoc]

theorem paired_one (Z : Grid) : paired 1 Z = Z := by
  change Matrix.of (paired 1 Z) = Matrix.of Z
  rw [paired_eq,transfer_one,transform,transpose_one,one_mul,mul_one]

theorem paired_smul (F : Local) (r : ℝ) (Z : Grid) :
    paired (r • F) Z = r^4 • paired F Z := by
  change Matrix.of (paired (r • F) Z) = r^4 • Matrix.of (paired F Z)
  rw [paired_eq,paired_eq,transfer_smul,transform,transform,transpose_smul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,show r^2*r^2=r^4 by ring]

theorem operator_covariance {F : Local} {x u : Axis} {r : ℝ}
    (h : localSpin x u * F = r • (F*localSpin bare 0)) (Z : Grid) :
    operator x u (paired F Z) = r^2 • paired F (operator bare 0 Z) := by
  obtain ⟨k,l⟩ := local_conj h
  change Matrix.of (applyRate x u (paired F Z)) = r^2 • Matrix.of (paired F (applyRate bare 0 Z))
  rw [law_rate,paired_eq,paired_eq,law_rate,law_covariance k l]

end Mediation.Herald
