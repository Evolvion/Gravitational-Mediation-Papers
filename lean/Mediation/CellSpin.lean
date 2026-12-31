import Mediation.CellThreshold
import Mediation.PlaneColumns

/-! Conditional single-axis bounds. A pair of weighted columns cancels
the two cross terms for each sample of the Gaussian separately. -/

noncomputable section
namespace Mediation.Cell
open scoped Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory Matrix Mediation.Field Mediation.Overlap
open Mediation.Twin Mediation.Ridge Mediation.Planes
set_option maxHeartbeats 2600000

variable {β : Type} [Fintype β] [DecidableEq β]

omit [DecidableEq β] in
def colLeft (o : Orbit β) (x : Axis) (A B v t : ℝ) :=
  (A*x.z) • o.v t + (B*v) • o.forward x.w t

omit [DecidableEq β] in
def colRight (o : Orbit β) (x : Axis) (A B v t : ℝ) :=
  (-B*x.z) • o.v (t+1) + (A*v) • o.backward x.w (t+1)

omit [DecidableEq β] in
theorem col_energy (o : Orbit β) (x : Axis) {A B v : ℝ} (t : ℝ)
    (unit : A^2+B^2=1) (hv : |v| ≤ 1) :
    cost (colLeft o x A B v t)+cost (colRight o x A B v t) ≤ 1 := by
  unfold colLeft colRight
  rw [cost_add,cost_add,cost_scale,cost_scale,cost_scale,cost_scale,
    o.cost_v,o.cost_v,o.cost_forward,o.cost_backward,dp_scale,dp_scale,
    dp_symm _ (o.v t),dp_symm _ (o.v (t+1)),dp_scale,dp_scale,
    o.forward_gram,o.backward_gram,add_sub_cancel_right]
  have e := pow_le_pow_left₀ (abs_nonneg v) hv 2
  rw [sq_abs,one_pow] at e
  have r := mul_le_mul_of_nonneg_right e (sq_nonneg ‖x.w‖)
  linear_combination (x.z^2+v^2*‖x.w‖^2)*unit + r + x.unit

omit [DecidableEq β] in
theorem col_eval (o : Orbit β) (x : Axis) {L : Sq β} (hl : L.IsHermitian) (A B v t : ℝ) :
    A*dp (colLeft o x A B v t) (L *ᵥ o.v t) +
    B*dp (colRight o x A B v t) (L *ᵥ o.v (t+1)) =
      o.integrand L x (A^2) (B^2) (2*A*B*v) t := by
  unfold colLeft colRight
  rw [dp_add,dp_add,dp_scale,dp_scale,dp_scale,dp_scale,
    o.forward_bell,o.backward_bell _ _ hl,add_sub_cancel_right]
  unfold Orbit.integrand Orbit.diagB form dp
  ring

theorem single_spin (o : Orbit β) (x : Axis) {L : Sq β} (hl : Binary L)
    {a b v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (unit : a+b=1) (hv : |v| ≤ 1) (t : ℝ) :
    |o.integrand L x a b (2*√(a*b)*v) t| ≤ 1 := by
  let A := √a
  let B := √b
  have qa : A^2 = a := Real.sq_sqrt ha
  have qb : B^2 = b := Real.sq_sqrt hb
  have ab : A^2+B^2=1 := by rw [qa,qb,unit]
  have c := col_energy o x t ab hv
  have e := col_eval o x (hermitian hl) A B v t
  rw [qa,qb,mul_assoc 2 A B] at e
  rw [sqrt_mul ha,← e]
  have l (s : ℝ) := scaled_step (x:=colLeft o x A B v t) zero_lt_one
    ((contract hl _).trans_eq (o.cost_v t)) s
  have r (s : ℝ) := scaled_step (x:=colRight o x A B v t) zero_lt_one
    ((contract hl _).trans_eq (o.cost_v (t+1))) s
  exact abs_le.mpr ⟨by linarith only [c,ab,l (-A),r (-B)],
    by linarith only [c,ab,l A,r B]⟩

theorem along_bound (o : Orbit β) (x : Axis) {L : Sq β} (hl : Binary L) (t : ℝ) :
    |x.z*o.diagB L t| ≤ 1 := by
  have p := single_spin o x hl (a:=1) (b:=0) (v:=0) zero_le_one le_rfl
    (by norm_num) (by norm_num) t
  simpa [Orbit.integrand] using p

theorem across_bound (o : Orbit β) (x : Axis) {L : Sq β} (hl : Binary L) (t : ℝ) :
    |o.edgeB L x.w t| ≤ 1 := by
  apply (o.edge_bound hl _ _).trans
  exact le_of_sq_le_sq (by linarith only [x.unit,sq_nonneg x.z]) zero_le_one

end Mediation.Cell
