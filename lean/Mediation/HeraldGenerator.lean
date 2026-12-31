import Mediation.HeraldTensor

/-! Entrywise verification of the constant generator on arbitrary Pauli
coordinates. The coherent part is the commutator with Z⊗Z/4, and the
decay is the double commutator with Z⊗I + I⊗Z divided by −8. -/

noncomputable section
namespace Mediation.Herald
open Mediation.Spin Matrix
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500

def signZ (i : Fin 2) : ℝ := if i=0 then 1 else -1
def parity (i : Basis) : ℝ := signZ i.1 * signZ i.2
def totalZ (i : Basis) : ℝ := signZ i.1 + signZ i.2

def drift (i j : Basis) : ℂ :=
  -Complex.I/4*((parity i:ℂ)-parity j) - ((totalZ i:ℂ)-totalZ j)^2/8

def kEntry (i j : Fin 2) : ℂ := -Complex.I/2*((signZ i:ℂ)-signZ j)
def lEntry (i j : Fin 2) : ℂ := ((signZ i:ℂ)+signZ j)/2

theorem k_entry (x : Quad) (i j : Fin 2) :
    encode (KM bare 0 *ᵥ x) i j = kEntry i j * encode x i j := by
  rw [K_action,bare_spin]
  fin_cases i <;> fin_cases j <;>
    simp [action,kEntry,signZ,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;> ring

theorem l_entry (x : Quad) (i j : Fin 2) :
    encode (LM bare 0 *ᵥ x) i j = lEntry i j * encode x i j := by
  rw [L_action,bare_spin]
  fin_cases i <;> fin_cases j <;>
    simp [action,lEntry,signZ,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;> ring

theorem drift_entry (i j : Basis) :
    let a := kEntry i.1 j.1
    let b := kEntry i.2 j.2
    let c := lEntry i.1 j.1
    let d := lEntry i.2 j.2
    (a*a+b*b+a*b+a*b+a*d+c*b)/2 = drift i j := by
  dsimp only [kEntry,lEntry,drift,parity,totalZ]
  push_cast
  linear_combination ((signZ i.1:ℂ)+signZ i.2-signZ j.1-signZ j.2)^2/8 * Complex.I_sq

theorem law_add (A B X Y : RealMap) : law A B (X+Y) = law A B X + law A B Y := by
  simp only [law,mul_add,add_mul,smul_add]
  abel

theorem tensor_law (Z : RealMap) (i j : Basis) :
    tensorMap (law (KM bare 0) (LM bare 0) Z) i j =
      drift i j * tensorMap Z i j := by
  apply product_induction Z
  · simp [law]
  · intro X Y a b
    rw [law_add,map_add,map_add,Matrix.add_apply,Matrix.add_apply,mul_add,a,b]
  intro x y
  obtain ⟨i,k⟩ := i
  obtain ⟨j,l⟩ := j
  simp only [law,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_transpose,
    map_smul,map_add,tensor_product,Matrix.smul_apply,Complex.real_smul,Matrix.add_apply,
    kronecker_apply,k_entry,l_entry]
  push_cast
  rw [← drift_entry]
  ring

def comm (A B : Native) := A*B-B*A
def diag (z : Basis → ℝ) : Native := Matrix.diagonal (fun i => (z i : ℂ))

theorem comm_entry (z : Basis → ℝ) (ρ : Native) (i j : Basis) :
    comm (diag z) ρ i j = ((z i:ℂ)-z j)*ρ i j := by
  rw [comm,diag,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

theorem bare_generator (Z : Grid) :
    let ρ := tensorMap (Matrix.of Z)
    tensorMap (Matrix.of (applyRate bare 0 Z)) =
      (-Complex.I/4) • comm (diag parity) ρ -
      (1/8:ℂ) • comm (diag totalZ) (comm (diag totalZ) ρ) := by
  ext i j
  rw [law_rate,tensor_law,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,
    comm_entry,comm_entry,comm_entry,drift]
  simp only [smul_eq_mul]
  ring

end Mediation.Herald
