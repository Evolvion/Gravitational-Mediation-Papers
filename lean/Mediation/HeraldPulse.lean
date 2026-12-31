import Mediation.HeraldBlocks
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Appendix D, finite filtered intervals in the real Pauli model.
The interval is the exact exponential of the equal-site frozen
generator on all sixteen entries. Neither its velocity nor its
finite-duration invariant is a hypothesis. -/

noncomputable section
namespace Mediation.Herald
open Mediation.Spin NormedSpace
set_option maxHeartbeats 4200000
set_option maxRecDepth 3000

abbrev Grid := Fin 4 → Fin 4 → ℝ
abbrev Plane := ℝ × ℝ

/-- K²R/2 + R(K²)ᵀ/2 + KRKᵀ + (KRLᵀ+LRKᵀ)/2. -/
def applyRate (x u : Axis) (Z : Grid) (i j : Fin 4) :=
  ∑ a, ∑ b, (K x u i a * K x u a b * Z b j + Z i b * K x u j a * K x u a b +
    2*K x u i a * Z a b * K x u j b +
    K x u i a * Z a b * L x u j b + L x u i a * Z a b * K x u j b)/2

def generator (x u : Axis) : Grid →ₗ[ℝ] Grid where
  toFun := applyRate x u
  map_add' A B := by
    funext i j
    simp only [applyRate,Pi.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  map_smul' c A := by
    funext i j
    simp only [applyRate,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring

def operator (x u : Axis) := (generator x u).toContinuousLinearMap
def pulse (x u : Axis) (Z : Grid) (d : ℝ) := exp (d • operator x u) Z

theorem pulse_zero (x u : Axis) (Z : Grid) : pulse x u Z 0 = Z := by
  simp [pulse]

theorem pulse_deriv (x u : Axis) (Z : Grid) (d : ℝ) (i j : Fin 4) :
    HasDerivAt (fun v => pulse x u Z v i j) (applyRate x u (pulse x u Z d) i j) d := by
  have h := (hasDerivAt_exp_smul_const' (operator x u) d).clm_apply (hasDerivAt_const d Z)
  rw [map_zero,add_zero,mul_apply_eq_comp] at h
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j

def raw (t : Axis) : Grid := fun i j => if i=j then frame t i else 0

theorem rate_agrees (x u t : Axis) (i : Fin 4) :
    applyRate x u (raw t) i i = rate t x u x u 1 1 i := by
  fin_cases i <;> simp [applyRate,raw,rate,Fin.sum_univ_succ] <;> ring

def antisym (Z : Grid) := Z 0 0-Z 1 1-Z 2 2-Z 3 3

theorem generator_antisym (x u : Axis) (Z : Grid) :
    antisym (applyRate x u Z) = -(∑ i, x i * u i)*antisym Z := by
  simp [antisym,applyRate,K,L,Fin.sum_univ_succ]
  ring

theorem conserved {x u : Axis} (ho : ortho x u) (Z : Grid) (d : ℝ) :
    antisym (pulse x u Z d) = antisym Z := by
  let f (v : ℝ) := antisym (pulse x u Z v)
  have df (v) : HasDerivAt f 0 v := by
    have h := pulse_deriv x u Z v
    have h' := (((h 0 0).sub (h 1 1)).sub (h 2 2)).sub (h 3 3)
    have e := generator_antisym x u (pulse x u Z v)
    unfold ortho at ho
    rw [ho,neg_zero,zero_mul] at e
    rw [← e]
    exact h'
  have e := is_const_of_deriv_eq_zero (fun v => (df v).differentiableAt)
    (fun v => (df v).deriv) d 0
  simpa only [f,pulse_zero] using e

/-- Normalize by the trace and keep the transverse average and the
longitudinal entry, exactly the two coordinates retained by the twirl. -/
def twirl (Z : Grid) : Plane :=
  ((Z 1 1+Z 2 2)/(2*Z 0 0),Z 3 3/Z 0 0)

def state (p : Plane) := raw ![p.1,p.1,p.2]
def out (x u : Axis) (p : Plane) (d : ℝ) := pulse x u (state p) d
def traceAt (x u : Axis) (p : Plane) (d : ℝ) := out x u p d 0 0
def turn (x u : Axis) (p : Plane) (d : ℝ) := twirl (out x u p d)

theorem at_zero (x u : Axis) (p : Plane) :
    traceAt x u p 0 = 1 ∧ turn x u p 0 = p := by
  simp [traceAt,turn,twirl,out,pulse_zero,state,raw,frame]

theorem rescaled (x u : Axis) (p : Plane) (i : Fin 4) :
    HasDerivAt (fun d => out x u p d i i/traceAt x u p d)
      (rate ![p.1,p.1,p.2] x u x u 1 1 i -
       frame ![p.1,p.1,p.2] i * rate ![p.1,p.1,p.2] x u x u 1 1 0) 0 := by
  have h := pulse_deriv x u (state p) 0
  have e : pulse x u (state p) 0 0 0 = 1 := (at_zero x u p).1
  have d := (h i i).div (h 0 0) (by linarith only [e])
  rw [e,pulse_zero, state, rate_agrees, rate_agrees] at d
  simpa only [mul_one,one_pow,div_one,show raw ![p.1,p.1,p.2] i i = frame ![p.1,p.1,p.2] i by
    simp [raw]] using! d

def instantaneous (x u : Axis) (p : Plane) (i : Fin 4) :=
  rate ![p.1,p.1,p.2] x u x u 1 1 i -
    frame ![p.1,p.1,p.2] i * rate ![p.1,p.1,p.2] x u x u 1 1 0

theorem turn_deriv (x u : Axis) (p : Plane) :
    HasDerivAt (fun d => (turn x u p d).1)
      ((instantaneous x u p 1+instantaneous x u p 2)/2) 0 ∧
    HasDerivAt (fun d => (turn x u p d).2) (instantaneous x u p 3) 0 := by
  refine ⟨?_,rescaled x u p 3⟩
  have h := ((rescaled x u p 1).add (rescaled x u p 2)).div_const 2
  convert h using 1
  · funext d
    simp only [turn,twirl,traceAt,Pi.add_apply]
    ring
  · rfl

end Mediation.Herald
