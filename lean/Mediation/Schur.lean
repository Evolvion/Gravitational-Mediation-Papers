import Mediation.Geometry
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Papers I and III. Entrywise exponential positivity is obtained by the
Schur product theorem and the scalar binomial limit. -/

noncomputable section
namespace Mediation.Kernel
open scoped ComplexConjugate ComplexOrder Matrix Topology
open Matrix Filter
set_option maxHeartbeats 3200000
variable {ι : Type*} [Fintype ι]

theorem ones_positive : (Matrix.of fun _ _ : ι => (1:ℂ)).PosSemidef := by
  convert posSemidef_vecMulVec_self_star (fun _ : ι => (1:ℂ)) using 1
  ext i j
  simp [vecMulVec]

theorem schur_pow {X : Matrix ι ι ℂ} (h : X.PosSemidef) (n : ℕ) :
    (Matrix.of fun i j => X i j ^ n).PosSemidef := by
  induction n with
  | zero => simpa only [pow_zero] using (ones_positive (ι:=ι))
  | succ n ih =>
    convert ih.hadamard h using 1
    ext i j
    simp [pow_succ]

theorem schur_exp {X : Matrix ι ι ℂ} (h : X.PosSemidef) :
    (Matrix.of fun i j => Complex.exp (X i j)).PosSemidef := by
  let P (n : ℕ) := Matrix.of fun i j => (1 + X i j / (n:ℂ)) ^ n
  have hp (n : ℕ) : (P n).PosSemidef := by
    have hc : 0 ≤ (n:ℝ)⁻¹ := by positivity
    convert schur_pow (ones_positive.add (h.smul hc)) n using 1
    ext i j
    simp [P, Complex.real_smul, div_eq_mul_inv, mul_comm]
  have ht : Tendsto P atTop (𝓝 (Matrix.of fun i j => Complex.exp (X i j))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact Complex.tendsto_one_add_div_pow_exp _
  exact posSemidef_is_closed.mem_of_tendsto ht (Eventually.of_forall hp)

def centered (G : Matrix ι ι ℂ) (i j : ι) := G i j - (G i i + G j j)/2

def gaussian (G : Matrix ι ι ℂ) (x : ℝ) :=
  Matrix.of fun i j => Complex.exp (↑x * centered G i j)

theorem gaussian_positive {G : Matrix ι ι ℂ} (h : G.PosSemidef) {x : ℝ} (hx : 0 ≤ x) :
    (gaussian G x).PosSemidef := by
  have hp := schur_exp (h.smul hx)
  let v (s : ι) := Complex.exp (-(x:ℂ)*G s s/2)
  have hv (s : ι) : conj (v s) = v s := by
    have hz : conj (G s s) = G s s := h.isHermitian.apply _ _
    simp [v,← Complex.exp_conj,hz,map_ofNat]
  convert hp.hadamard (posSemidef_vecMulVec_self_star v) using 1
  ext s t
  simp only [gaussian,centered,of_apply,hadamard_apply,Matrix.smul_apply,Complex.real_smul,
    vecMulVec,Pi.star_apply,Complex.star_def,hv]
  unfold v
  rw [show (x:ℂ)*(G s t-(G s s+G t t)/2) =
    (x:ℂ)*G s t + (-(x:ℂ)*G s s/2 + -(x:ℂ)*G t t/2) by ring,
    Complex.exp_add,Complex.exp_add]

end Mediation.Kernel
