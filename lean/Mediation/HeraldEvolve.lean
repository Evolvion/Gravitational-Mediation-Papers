import Mediation.HeraldGenerator

/-! Exact finite-time solution of the physical master equation, with
no regularity hypothesis on an implementation. -/

noncomputable section
namespace Mediation.Herald
open Mediation.Spin Matrix
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

def asMatrix (Z : Grid) := tensorMap (Matrix.of Z)

def readout (i j : Basis) : Grid →ₗ[ℝ] ℂ where
  toFun Z := asMatrix Z i j
  map_add' X Y := by
    change tensorMap (Matrix.of X + Matrix.of Y) i j = _
    rw [map_add,Matrix.add_apply]
    rfl
  map_smul' c X := by
    change tensorMap (c • Matrix.of X) i j = _
    rw [map_smul,Matrix.smul_apply]
    rfl

theorem entry_deriv (i j : Basis) (Z : Grid) (d : ℝ) :
    HasDerivAt (fun t => asMatrix (pulse bare 0 Z t) i j)
      (drift i j * asMatrix (pulse bare 0 Z d) i j) d := by
  have a : HasDerivAt (fun t => pulse bare 0 Z t)
      (applyRate bare 0 (pulse bare 0 Z d)) d :=
    hasDerivAt_pi.mpr (fun k => hasDerivAt_pi.mpr (pulse_deriv _ _ _ _ k))
  have b := (hasDerivAt_const d (readout i j).toContinuousLinearMap).clm_apply a
  rw [_root_.zero_apply,zero_add] at b
  unfold asMatrix
  rw [← tensor_law,← law_rate]
  exact b

theorem evolve_scalar {f : ℝ → ℂ} {a : ℂ}
    (h : ∀ t, HasDerivAt f (a*f t) t) (d : ℝ) :
    f d = Complex.exp (d*a) * f 0 := by
  let g (t : ℝ) := Complex.exp (-(t:ℂ)*a)*f t
  have p (t : ℝ) : HasDerivAt g 0 t := by
    convert (((hasDerivAt_id' t).ofReal_comp.neg.mul_const a).cexp).mul (h t) using 1
    norm_num
    ring
  have e := is_const_of_deriv_eq_zero (fun t => (p t).differentiableAt)
    (fun t => (p t).deriv) d 0
  simp only [g,Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero,one_mul] at e
  rw [← e,← mul_assoc,← Complex.exp_add,neg_mul,add_neg_cancel,Complex.exp_zero,one_mul]

def evolve (d : ℝ) (ρ : Native) : Native :=
  Matrix.of (fun i j => Complex.exp (d*drift i j) * ρ i j)

theorem evolve_eq (d : ℝ) (Z : Grid) :
    asMatrix (pulse bare 0 Z d) = evolve d (asMatrix Z) := by
  ext i j
  have k := evolve_scalar (entry_deriv i j Z) d
  rw [pulse_zero] at k
  exact k

theorem evolve_trace (d : ℝ) (ρ : Native) :
    (evolve d ρ).trace = ρ.trace := by
  simp [Matrix.trace,evolve,drift]

end Mediation.Herald
