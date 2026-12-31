import Mediation.HeraldWeighted

/-! The singlet and the three orthogonal triplet amplitudes are
unnormalized. Their phases are chosen so that the sum and difference
of each triplet with the singlet are product vectors. -/

noncomputable section
namespace Mediation.Herald
open Matrix Set
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

def sing : Local := !![0,1;-1,0]
def tripX : Local := !![Complex.I,0;0,Complex.I]
def tripY : Local := !![1,0;0,-1]
def tripZ : Local := !![0,1;1,0]

def core (s x y z : ℝ) :=
  ((1+s)/4) • projector sing + (x/4) • projector tripX +
    (y/4) • projector tripY + (z/4) • projector tripZ

def coreWeights (s x y z : ℝ) : Fin 4 → ℂ :=
  ![(x:ℂ)/2,y/2,z/2,(1+s)/2]

theorem ordered_core (s x y z : ℝ) :
    ordered (core s x y z) =
      let a : ℂ := (x+y)/4
      let b : ℂ := (x-y)/4
      let c : ℂ := (1+s+z)/4
      let d : ℂ := (z-(1+s))/4
      !![a,0,0,b;0,c,d,0;0,d,c,0;b,0,0,a] := by
  ext i j
  rw [ordered,Matrix.reindex_apply,Matrix.submatrix_apply]
  have e (k : Fin 4) := congrFun ordering_table k
  rw [e i,e j]
  fin_cases i <;> fin_cases j <;>
    simp [core,projector_apply,sing,tripX,tripY,tripZ,Complex.real_smul] <;> ring

theorem core_spectrum (s x y z : ℝ) :
    ordered (core s x y z)*bellMatrix =
      bellMatrix * Matrix.diagonal (coreWeights s x y z) := by
  rw [ordered_core]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bellMatrix,coreWeights,Matrix.mul_apply,Fin.sum_univ_four,
      Matrix.diagonal_apply] <;> ring

theorem core_det (s x y z : ℝ) : (core s x y z).det =
    (((1+s)*x*y*z/16:ℝ):ℂ) := by
  have t := congrArg Matrix.det (core_spectrum s x y z)
  rw [Matrix.det_mul,Matrix.det_mul,mul_comm bellMatrix.det] at t
  have k := mul_right_cancel₀ bell_det_nonzero t
  rw [ordered,Matrix.det_reindex_self,Matrix.det_diagonal] at k
  rw [k]
  simp [coreWeights,Fin.prod_univ_four]
  ring

theorem sing_cost : cost sing = 2 := by simp [cost,sing,Matrix.det_fin_two]

def Matched (A : Local) := cost A = 2 ∧ cost (sing+A) = 0 ∧ cost (sing-A) = 0

theorem matched_X : Matched tripX := by
  simp [Matched,cost,sing,tripX,Matrix.det_fin_two]

theorem matched_Y : Matched tripY := by
  norm_num [Matched,cost,sing,tripY,Matrix.det_fin_two]

theorem matched_Z : Matched tripZ := by
  norm_num [Matched,cost,sing,tripZ,Matrix.det_fin_two]

end Mediation.Herald
