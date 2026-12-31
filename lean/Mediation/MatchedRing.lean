import Mediation.PolygonSignal

/-! Matched Gaussian moments of Paper III. The physical noise constraint
supplies a direct positive factorization. The ratio r multiplies Bob's
amplitude, so his squared displacement is r²x. -/

noncomputable section
namespace Mediation.RingProbe
open scoped Matrix ComplexOrder ComplexConjugate
open Matrix Mediation.Field
set_option maxHeartbeats 3600000

def matched (p d : ℝ) (w : ℂ) : Probe.Moments :=
  ![![w,p+1,p+d,w],![p,conj w,conj w,p+d],
    ![p+d,conj w,conj w,p+1],![w,p+d,p,w]]

def factor (r : ℝ) : Fin 4 → ℂ := ![1,1,r,r]

def scaleBob (r : ℝ) (M : Probe.Moments) : Probe.Moments :=
  fun i j => factor r i * M i j * factor r j

def moments (p d r : ℝ) (w : ℂ) := scaleBob r (matched p d w)

def noise (y : ℝ) (w : ℂ) : Sq Bit := Matrix.of ![![y,conj w],![w,y]]

theorem noise_positive {y : ℝ} {w : ℂ} (h : ‖w‖ ≤ y) :
    (noise y w).PosSemidef := by
  have hp : (noise ‖w‖ w).PosSemidef := by
    by_cases hw : w = 0
    · have he : noise ‖w‖ w = 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [noise,hw]
      rw [he]
      exact Matrix.PosSemidef.zero
    let z : Bit → ℂ := ![‖w‖,w]
    have hn := norm_ne_zero_iff.mpr hw
    have hc : (‖w‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
    have he : noise ‖w‖ w = ‖w‖⁻¹ • Matrix.vecMulVec z (star z) := by
      ext i j
      rw [Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.star_apply]
      fin_cases i <;> fin_cases j <;>
        simp [noise,z,Complex.real_smul,Complex.mul_conj,Complex.normSq_eq_norm_sq] <;>
        field_simp
    rw [he]
    exact (Matrix.posSemidef_vecMulVec_self_star z).smul (by positivity : 0 ≤ ‖w‖⁻¹)
  have he : noise y w = noise ‖w‖ w + (y - ‖w‖) • (1 : Sq Bit) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [noise,Complex.real_smul]
  rw [he]
  exact hp.add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr h))

/-- The covariance splits as a squeezed-vacuum Gram matrix and classical
correlated displacement noise. The boundary of the noise cone is allowed. -/
theorem matched_positive {p d : ℝ} {w : ℂ} (hd : d < 1/2)
    (hw : ‖w‖ ≤ p - d^2/(1-2*d)) : (Probe.covariance (matched p d w)).PosSemidef := by
  let R : Matrix Bit (Fin 4) ℂ := Matrix.of ![![d,0,0,1-d],![0,1-d,d,0]]
  let T : Matrix Bit (Fin 4) ℂ := Matrix.of ![![1,0,0,1],![0,1,1,0]]
  have hn : 0 < 1 - 2*d := by linarith
  have hc : (1:ℂ) - 2*d ≠ 0 := by exact_mod_cast hn.ne'
  have he : Probe.covariance (matched p d w) =
      (1-2*d)⁻¹ • (Rᴴ * R) + Tᴴ * noise (p-d^2/(1-2*d)) w * T := by
    have hi := inv_mul_cancel₀ hc
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Probe.covariance,Probe.adj,matched,R,T,noise,Matrix.mul_apply,Bit,
        Fin.sum_univ_two,Complex.real_smul] <;> field_simp [hc] <;>
        first | ring1 | linear_combination -(d:ℂ) * hi
  rw [he]
  exact ((Matrix.posSemidef_conjTranspose_mul_self R).smul (inv_nonneg.mpr hn.le)).add
    ((noise_positive hw).conjTranspose_mul_mul_same T)

theorem scale_positive {M : Probe.Moments} (hm : (Probe.covariance M).PosSemidef) (r : ℝ) :
    (Probe.covariance (scaleBob r M)).PosSemidef := by
  let D := Matrix.diagonal (factor r)
  have he : Probe.covariance (scaleBob r M) = Dᴴ * Probe.covariance M * D := by
    ext i j
    rw [show D = Matrix.diagonal (factor r) from rfl,Matrix.diagonal_conjTranspose,
      Matrix.mul_diagonal,Matrix.diagonal_mul]
    fin_cases i <;> simp [Probe.covariance,Probe.adj,scaleBob,factor]
  rw [he]
  exact hm.conjTranspose_mul_mul_same D

theorem scale_vacuum (r : ℝ) : scaleBob r (vacuum 1) = vacuum ((r:ℂ)^2) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [scaleBob,vacuum,factor]
  ring

theorem matched_state (k l : ℕ) {p d : ℝ} {w : ℂ} (hd : d < 1/2)
    (hw : ‖w‖ ≤ p - d^2/(1-2*d)) (r : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (output k l (moments p d r w) x).PosSemidef ∧
    (output k l (moments p d r w) x).trace = 1 :=
  output_state k l (scale_positive (matched_positive hd hw) r) hx

theorem matched_drift (p d r : ℝ) (w : ℂ) :
    (drift (moments p d r w)).re = (p+d)*r - p*(1+r^2)/2 := by
  simp [drift,moments,matched,scaleBob,factor,Complex.mul_re]
  ring

end Mediation.RingProbe
