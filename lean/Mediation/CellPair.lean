import Mediation.CellSpin

/-! The two real correlations in a fixed spin plane give the three
bounded responses required by the scalar interpolation theorem. -/

noncomputable section
namespace Mediation.Cell
open scoped Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory Matrix Mediation.Field Mediation.Overlap
open Mediation.Twin Mediation.Ridge Mediation.Planes
set_option maxHeartbeats 2600000

variable {β : Type} [Fintype β] [DecidableEq β]

structure PairTest (β : Type) [Fintype β] [DecidableEq β] where
  o : Orbit β
  L : Sq β
  R : Sq β
  hl : Binary L
  hr : Binary R
  x : Axis
  y : Axis
  orthogonal : Perp x y

theorem unit_pair {r s x y : ℝ} (unit : r^2+s^2=1) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |r*x+s*y| ≤ √2 := by
  have p := pow_le_pow_left₀ (abs_nonneg x) hx 2
  have q := pow_le_pow_left₀ (abs_nonneg y) hy 2
  rw [sq_abs] at p q
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [Real.sq_sqrt (by norm_num),sq_abs]
  linear_combination p + q + (x^2+y^2)*unit + sq_nonneg (r*y-s*x)

def axisResponse (o : Orbit β) (L : Sq β) (x : Axis) (a b v : ℝ) :=
  o.integrand L x a b (2*√(a*b)*v)

omit [DecidableEq β] in
theorem axis_cont (o : Orbit β) (L : Sq β) (x : Axis) (a b v : ℝ) :
    Continuous (axisResponse o L x a b v) := by
  unfold axisResponse Orbit.integrand
  exact (((o.diag_cont L).const_mul a).sub
    (((o.diag_cont L).comp (continuous_id.add continuous_const)).const_mul b)).const_mul x.z
    |>.add ((o.edge_cont L x.w).const_mul _)

def axisAverage (o : Orbit β) (L : Sq β) (x : Axis) (n : ℝ) (m : ℤ)
    (F : ℤ → ℝ) (a b v : ℝ) := common n m F (axisResponse o L x a b v)

namespace PairTest
variable (P : PairTest β)

def left (r s t : ℝ) := r*(P.x.z*P.o.diagB P.L t)+s*(P.y.z*P.o.diagB P.R t)
def right (r s t : ℝ) := r*(-(P.x.z*P.o.diagB P.L (t+1)))+s*(-(P.y.z*P.o.diagB P.R (t+1)))
def cross (r s t : ℝ) := r*P.o.edgeB P.L P.x.w t+s*P.o.edgeB P.R P.y.w t

theorem response_eq (r s a b v t : ℝ) :
    response (P.left r s) (P.right r s) (P.cross r s) a b v t =
      r*axisResponse P.o P.L P.x a b v t+s*axisResponse P.o P.R P.y a b v t := by
  unfold response left right cross axisResponse Orbit.integrand
  ring

theorem responses {r s : ℝ} (unit : r^2+s^2=1) :
    Responses (P.left r s) (P.right r s) (P.cross r s) := by
  have c := P.o.diag_cont P.L
  have d := P.o.diag_cont P.R
  have e := P.o.edge_cont P.L P.x.w
  have f := P.o.edge_cont P.R P.y.w
  have cl : Continuous (P.left r s) := by unfold left; fun_prop
  have cr : Continuous (P.right r s) := by unfold right; fun_prop
  have ce : Continuous (P.cross r s) := by unfold cross; fun_prop
  refine ⟨cl,cr,ce,Tests.of_continuous cl cr ce ?_ ?_ ?_,?_⟩
  · intro t
    exact unit_pair unit (along_bound P.o P.x P.hl t) (along_bound P.o P.y P.hr t)
  · intro t
    unfold right
    apply unit_pair unit
    · rw [abs_neg]
      exact along_bound P.o P.x P.hl _
    · rw [abs_neg]
      exact along_bound P.o P.y P.hr _
  · intro t
    exact unit_pair unit (across_bound P.o P.x P.hl t) (across_bound P.o P.y P.hr t)
  · intro a b v ha hb sum hv t
    rw [P.response_eq]
    exact unit_pair unit (single_spin P.o P.x P.hl ha hb sum hv t)
      (single_spin P.o P.y P.hr ha hb sum hv t)

theorem score_eq {h : ℝ} (hh : 0 < h) (r s a b v : ℝ) :
    score (P.left r s) (P.right r s) (P.cross r s) h a b v =
      r*P.o.corr P.L P.x h a b (2*√(a*b)*v)+s*P.o.corr P.R P.y h a b (2*√(a*b)*v) := by
  have l := (P.o.corr_int hh P.hl P.x a b (2*√(a*b)*v)).const_mul r
  have k := (P.o.corr_int hh P.hr P.y a b (2*√(a*b)*v)).const_mul s
  unfold Orbit.corr
  rw [← integral_const_mul,← integral_const_mul,← integral_add l k]
  unfold score
  apply integral_congr_ae
  filter_upwards with t
  change density h t * response _ _ _ a b v t = _
  rw [P.response_eq]
  unfold axisResponse
  ring

end PairTest

end Mediation.Cell
