import Mediation.ProbeGram
import Mediation.Schur

/-! The finite Gaussian probe formula defines a density matrix for every
nonnegative squared coupling and every positive ordered moment matrix. -/

noncomputable section
namespace Mediation.Probe
open scoped ComplexOrder Matrix
open Matrix Mediation.Kernel

/-- x is the squared coupling. -/
def state (M : Moments) (x : ℝ) : Field.Sq Label :=
  Matrix.of fun s t => Complex.exp (↑x * exponent M (s,t)) / 9

theorem normalized (M : Moments) (x : ℝ) : (state M x).trace = 1 := by
  simp [trace,state,diagonal_zero,Label,Site,ZMod.card]

theorem state_positive {M : Moments} (h : (covariance M).PosSemidef) {x : ℝ} (hx : 0 ≤ x) :
    (state M x).PosSemidef := by
  have hp := gaussian_positive (gram_positive h).transpose hx
  convert hp.smul (by norm_num : (0:ℝ) ≤ 1/9) using 1
  ext i j
  simp [state,gaussian,centered,exponent_eq,Complex.real_smul]
  ring

end Mediation.Probe
