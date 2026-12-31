import Mediation.CellPair

/-! Equivalence between unit linear functionals and a two-axis squared
norm test. The negative coherence sign is obtained by rotating both
spin axes by π about the distinguished population axis. -/

noncomputable section
namespace Mediation.Cell
open scoped Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory Matrix Mediation.Field Mediation.Overlap
open Mediation.Twin Mediation.Ridge Mediation.Planes
set_option maxHeartbeats 2600000

variable {β : Type} [Fintype β] [DecidableEq β]

theorem Test.linear {f g k : ℝ → ℝ} {M N : ℝ} (p : Test f M) (q : Test g N)
    (i : Integrable k) (r s : ℝ) :
    expect k (fun x => r*f x+s*g x) = r*expect k f + s*expect k g := by
  unfold expect
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((p.int i).const_mul _) ((q.int i).const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem axis_test (o : Orbit β) (x : Axis) {L : Sq β} (hl : Binary L) (n : ℝ)
    {a b v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (unit : a+b=1) (hv : |v| ≤ 1) :
    Test (fun t => axisResponse o L x a b v (t/n)) 1 :=
  ⟨((axis_cont o L x a b v).comp (continuous_id.div_const n)).aestronglyMeasurable,
    fun _ => single_spin o x hl ha hb unit hv _⟩

theorem pair_square {X Y : ℝ} (all : ∀ r s : ℝ, r^2+s^2=1 → |r*X+s*Y| ≤ 1) :
    X^2+Y^2 ≤ 1 := by
  by_contra! h
  let d := √(X^2+Y^2)
  have pd : 0 < d := Real.sqrt_pos.mpr (by linarith only [h])
  have e : d^2 = X^2+Y^2 := Real.sq_sqrt (by positivity)
  have u : (X/d)^2+(Y/d)^2=1 := by
    rw [div_pow,div_pow,← add_div,← e,div_self (by positivity)]
  have l := (abs_le.mp (all _ _ u)).2
  rw [show X/d*X+Y/d*Y=(X^2+Y^2)/d by ring,← e,sq,mul_div_cancel_right₀ _ pd.ne'] at l
  nlinarith only [h,e,pd,l]

theorem pair_margin {X Y r s h n I : ℝ} (unit : r^2+s^2=1)
    (checked : X^2+Y^2 ≤ 1-3*(splineError h n+I)) : |r*X+s*Y| ≤ margin h n I := by
  have p := add_nonneg (sq_nonneg X) (sq_nonneg Y)
  apply le_of_sq_le_sq _ (by unfold margin; linarith only [p,checked])
  rw [sq_abs,margin]
  linear_combination checked + (X^2+Y^2)*unit + sq_nonneg (r*Y-s*X) +
    9/4 * sq_nonneg (splineError h n+I)

def phaseAxis (x : Axis) : Axis := ⟨x.z,-x.w,by rw [norm_neg,x.unit]⟩

theorem phase_perp {x y : Axis} (h : Perp x y) : Perp (phaseAxis x) (phaseAxis y) := by
  simp [Perp,phaseAxis] at h ⊢
  exact h

omit [DecidableEq β] in
theorem phase_response (o : Orbit β) (L : Sq β) (x : Axis) (a b v t : ℝ) :
    axisResponse o L (phaseAxis x) a b v t = axisResponse o L x a b (-v) t := by
  simp [axisResponse,Orbit.integrand,phaseAxis,Orbit.edgeB,Orbit.phase]
  ring

omit [DecidableEq β] in
theorem phase_average (o : Orbit β) (L : Sq β) (x : Axis)
    (n : ℝ) (m : ℤ) (F : ℤ → ℝ) (a b v : ℝ) :
    axisAverage o L (phaseAxis x) n m F a b v = axisAverage o L x n m F a b (-v) := by
  simp only [axisAverage,common,phase_response]

namespace PairTest
variable (P : PairTest β)

def phase : PairTest β := ⟨P.o,P.L,P.R,P.hl,P.hr,phaseAxis P.x,phaseAxis P.y,
  phase_perp P.orthogonal⟩

theorem quadrature_eq (r s n : ℝ) (m : ℤ) (F : ℤ → ℝ)
    {a b v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (unit : a+b=1) (hv : |v| ≤ 1) :
    quadrature (P.left r s) (P.right r s) (P.cross r s) n m F a b v =
      r*axisAverage P.o P.L P.x n m F a b v+s*axisAverage P.o P.R P.y n m F a b v := by
  have p := axis_test P.o P.x P.hl n ha hb unit hv
  have q := axis_test P.o P.y P.hr n ha hb unit hv
  have e := (response_cont (L:=P.left r s) (R:=P.right r s) (E:=P.cross r s)
    (by unfold left; have := P.o.diag_cont P.L; have := P.o.diag_cont P.R; fun_prop)
    (by unfold right; have := P.o.diag_cont P.L; have := P.o.diag_cont P.R; fun_prop)
    (by unfold cross; have := P.o.edge_cont P.L P.x.w; have := P.o.edge_cont P.R P.y.w; fun_prop)
    a b v).comp (continuous_id.div_const n)
  have rr : Test (fun t => response (P.left r s) (P.right r s) (P.cross r s) a b v (t/n))
      (|r|+|s|) := by
    refine ⟨e.aestronglyMeasurable,fun t => ?_⟩
    rw [P.response_eq]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (p.bound t))
      (mul_le_of_le_one_right (abs_nonneg _) (q.bound t))
  rw [quadrature,axisAverage,axisAverage,← common_expect n m F rr,
    ← common_expect n m F p,← common_expect n m F q]
  simp only [P.response_eq]
  exact p.linear q (synth_int _ _) _ _

end PairTest

end Mediation.Cell
