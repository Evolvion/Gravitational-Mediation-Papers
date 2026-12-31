import Mediation.HeraldNegative

/-! Spectral negativity of the native states produced by the finite
protocols. This holds directly on the emitted computational matrices. -/

noncomputable section
namespace Mediation.Herald
open Matrix Set
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

theorem ordered_pt (ρ : Native) :
    ordered (pt ρ) = partialTranspose (ordered ρ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def normalizedBell := (Real.sqrt 2)⁻¹ • bellMatrix

theorem normalizedBell_isometry : normalizedBellᴴ*normalizedBell = 1 := by
  rw [normalizedBell,Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    bell_norm,smul_smul,← sq,inv_pow,Real.sq_sqrt (by norm_num)]
  ext i j
  simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  push_cast
  ring

theorem emitted_neg (p : Plane) : nativeNeg (emitted p) = negativity p := by
  rw [← negative_parts]
  apply native_neg_diag normalizedBell_isometry
  rw [ordered_pt,show ordered (emitted p) = computational p from emitted_computational p,
    mul_assoc]
  have e : partialTranspose (computational p) * normalizedBell =
      normalizedBell * Matrix.diagonal
        (fun i : Fin 4 => ((1/2-populations p (3-i):ℝ):ℂ)) := by
    rw [normalizedBell,Matrix.mul_smul,transpose_spectrum,Matrix.smul_mul]
  rw [e,← mul_assoc,normalizedBell_isometry,one_mul]

theorem read_score (p : Plane) : concurrence p ≤ 2*nativeNeg (emitted p) := by
  rw [emitted_neg]
  have t (i : Fin 4) : max 0 (populations p i - 1/2) ≤ negativity p :=
    Finset.single_le_sum (f:=fun i => max 0 (populations p i - 1/2))
      (fun _ _ => le_max_left _ _) (Finset.mem_univ _)
  have f (i : Fin 4) : populations p i ≤ negativity p + 1/2 := by
    linarith only [(le_max_right _ _).trans (t i)]
  have g : 0 ≤ negativity p := (le_max_left _ _).trans (t 0)
  rw [concurrence]
  exact max_le (by linarith only [g]) (by
    linarith only [max_le (max_le (f 0) (f 1)) (max_le (f 2) (f 3))])

end Mediation.Herald
