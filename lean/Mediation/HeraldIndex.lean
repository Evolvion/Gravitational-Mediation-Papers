import Mediation.HeraldProtocol

/-! The reconstructed states use computational order 00, 01, 10, 11.
Bell coordinates preserve the determinant exactly. Their diagonal
entries are genuine probabilities for all realized outputs. -/

noncomputable section
namespace Mediation.Herald
open Mediation.Spin Matrix
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

def ordering : Basis ≃ Fin 4 := finProdFinEquiv

theorem ordering_table : (fun i : Fin 4 => ordering.symm i) =
    ![((0,0):Basis),(0,1),(1,0),(1,1)] := by
  funext i
  fin_cases i <;> rfl

theorem emitted_formula (p : Plane) :
    emitted p = (1/4:ℝ) • ∑ i, frame ![p.1,p.1,p.2] i • (sigma i ⊗ₖ sigma i) := by
  simp [emitted,asMatrix,state,raw,tensorMap,ite_smul]

theorem emitted_computational (p : Plane) :
    Matrix.reindex ordering ordering (emitted p) = computational p := by
  rw [Matrix.reindex_apply,emitted_formula]
  ext i j
  rw [Matrix.submatrix_apply]
  have e (k : Fin 4) := congrFun ordering_table k
  rw [e i,e j]
  fin_cases i <;> fin_cases j <;>
    simp [computational,Fin.sum_univ_four,frame,sigma,encode,Pi.single_apply,Complex.real_smul] <;> ring_nf

theorem bell_det_nonzero : bellMatrix.det ≠ 0 := by
  apply Matrix.det_ne_zero_of_left_inverse (B := (1/2:ℂ) • bellMatrixᴴ)
  rw [Matrix.smul_mul,bell_norm,smul_smul]
  norm_num

theorem emitted_det (p : Plane) : (emitted p).det = (bell p).det := by
  rw [← Matrix.det_reindex_self ordering,emitted_computational]
  have h := congrArg Matrix.det (bell_spectrum p)
  rw [Matrix.det_mul,Matrix.det_mul,mul_comm bellMatrix.det] at h
  exact mul_right_cancel₀ bell_det_nonzero h

theorem emitted_bell_pos {p : Plane} (h : (emitted p).PosSemidef) :
    (bell p).PosSemidef := by
  have a : (computational p).PosSemidef := by
    rw [← emitted_computational,Matrix.reindex_apply]
    exact h.submatrix _
  have b := a.conjTranspose_mul_mul_same bellMatrix
  rw [mul_assoc,bell_spectrum,← mul_assoc,bell_norm,Matrix.smul_mul,one_mul] at b
  have c := b.smul (show (0:ℂ) ≤ 1/2 by norm_num [Complex.nonneg_iff])
  rw [smul_smul,show (1/2:ℂ)*2=1 by norm_num,one_smul] at c
  exact c

theorem populations_nonnegative {p : Plane} (h : (emitted p).PosSemidef) (i : Fin 4) :
    0 ≤ populations p i := by
  have e := (emitted_bell_pos h).diag_nonneg (i := i)
  simpa [bell] using (Complex.nonneg_iff.mp e).1

end Mediation.Herald
