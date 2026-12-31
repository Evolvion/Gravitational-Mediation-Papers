import Mediation.HeraldImplement

/-! The two local unitaries realizing the finite twirl. Three independent
shared bits choose a half-turn, a quarter-turn and a bit flip. -/

noncomputable section
namespace Mediation.Herald
open Matrix
set_option maxHeartbeats 4200000
set_option maxRecDepth 3500

def quarter : Local := !![1,0;0,Complex.I]
def exchange : Local := !![0,1;1,0]
def rotate : RealMap := !![1,0,0,0;0,0,-1,0;0,1,0,0;0,0,0,1]
def reflect : RealMap := !![1,0,0,0;0,1,0,0;0,0,-1,0;0,0,0,-1]

theorem quarter_unitary : quarterᴴ*quarter = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quarter,Matrix.mul_apply,Fin.sum_univ_two]

theorem exchange_unitary : exchangeᴴ*exchange = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exchange,Matrix.mul_apply,Fin.sum_univ_two]

theorem quarter_transfer : transfer quarter = rotate := by
  apply Matrix.mulVec_injective
  funext z
  apply encode_injective
  rw [transfer_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_two] <;>
    simp [quarter,rotate,encode,Matrix.mulVec,dotProduct,Fin.sum_univ_four,
      Complex.mul_re,Complex.mul_im]

theorem exchange_transfer : transfer exchange = reflect := by
  apply Matrix.mulVec_injective
  funext z
  apply encode_injective
  rw [transfer_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_two] <;>
    simp [exchange,reflect,encode,Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;> ring

def rotIndex : Fin 4 → Fin 4 := ![0,2,1,3]
def rotSign : Quad := ![1,-1,1,1]
def refSign : Quad := ![1,1,-1,-1]

theorem rotated (Z : Grid) (i j : Fin 4) :
    paired quarter Z i j = rotSign i * rotSign j * Z (rotIndex i) (rotIndex j) := by
  change Matrix.of (paired quarter Z) i j = _
  rw [paired_eq,quarter_transfer,transform]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four] <;>
    simp [rotate,rotSign,rotIndex]

theorem reflected (Z : Grid) (i j : Fin 4) :
    paired exchange Z i j = refSign i * refSign j * Z i j := by
  change Matrix.of (paired exchange Z) i j = _
  rw [paired_eq,exchange_transfer,transform]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four] <;>
    simp [reflect,refSign]

def averageBit (F : Local) (Z : Grid) := (1/2:ℝ) • (Z + paired F Z)
def average (Z : Grid) := averageBit exchange (averageBit quarter (averageBit (quarter*quarter) Z))

theorem average_formula (Z : Grid) : average Z =
    ![![Z 0 0,0,0,0],![0,(Z 1 1+Z 2 2)/2,0,0],
      ![0,0,(Z 1 1+Z 2 2)/2,0],![0,0,0,Z 3 3]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [average,averageBit,paired_mul,rotated,reflected,rotSign,rotIndex,refSign] <;> ring

theorem average_normalized {Z : Grid} (h : 0 < Z 0 0) :
    average Z = (Z 0 0) • state (twirl Z) := by
  rw [average_formula]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [state,twirl,raw,Spin.frame] <;> field_simp

theorem bob_phase (p : Plane) :
    Matrix.of (state p)*(transfer (quarter*quarter))ᵀ = Matrix.of (state (-p.1,p.2)) := by
  rw [transfer_mul,quarter_transfer]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four] <;>
    simp [rotate,state,raw,Spin.frame]

end Mediation.Herald
