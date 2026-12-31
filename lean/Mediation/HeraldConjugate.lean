import Mediation.HeraldPauli

/-! Derivation of the K and L matrices from the complex local operations
and their covariance under the nonunitary filters. -/

noncomputable section
namespace Mediation.Herald
open Mediation.Spin Matrix
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

def KM (x u : Axis) : RealMap := Matrix.of (K x u)
def LM (x u : Axis) : RealMap := Matrix.of (L x u)

def action (a b : ℂ) (H E : Local) := a • (H * E) + b • (E * Hᴴ)

theorem K_action (x u : Axis) (z : Quad) : encode (KM x u *ᵥ z) =
    action (-Complex.I/2) (Complex.I/2) (localSpin x u) (encode z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp only [action,Matrix.add_apply,Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_two] <;>
    simp [KM,K,encode,localSpin,pauli,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Complex.mul_re,Complex.mul_im] <;> ring

theorem L_action (x u : Axis) (z : Quad) : encode (LM x u *ᵥ z) =
    action (1/2) (1/2) (localSpin x u) (encode z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp only [action,Matrix.add_apply,Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_two] <;>
    simp [LM,L,K,encode,localSpin,pauli,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Complex.mul_re,Complex.mul_im] <;> ring

theorem act_conj {H B F : Local} {r : ℝ} (h : H*F = r • (F*B)) (a b : ℂ) (E : Local) :
    action a b H (F*E*Fᴴ) = r • (F * action a b B E * Fᴴ) := by
  have hc := congrArg Matrix.conjTranspose h
  simp only [conjTranspose_mul,conjTranspose_smul,star_trivial] at hc
  have l : H * (F*E*Fᴴ) = r • (F*(B*E)*Fᴴ) := by
    rw [← mul_assoc,← mul_assoc,h,Matrix.smul_mul,Matrix.smul_mul,mul_assoc F B E]
  have k : F*E*Fᴴ*Hᴴ = r • (F*(E*Bᴴ)*Fᴴ) := by
    rw [mul_assoc (F*E),hc,Matrix.mul_smul]
    simp only [mul_assoc]
  rw [action,action,l,k,mul_add,add_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,smul_add,smul_comm a r,smul_comm b r]

theorem local_conj {F : Local} {x u : Axis} {r : ℝ}
    (h : localSpin x u * F = r • (F*localSpin bare 0)) :
    KM x u * transfer F = r • (transfer F * KM bare 0) ∧
    LM x u * transfer F = r • (transfer F * LM bare 0) := by
  constructor <;> apply Matrix.mulVec_injective <;> funext z <;> apply encode_injective
  · rw [Matrix.smul_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
      encode_smul,K_action,transfer_eq,transfer_eq,K_action,act_conj h]
  · rw [Matrix.smul_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
      encode_smul,L_action,transfer_eq,transfer_eq,L_action,act_conj h]

end Mediation.Herald
