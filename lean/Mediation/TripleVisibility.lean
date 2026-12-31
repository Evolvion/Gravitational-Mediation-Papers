import Mediation.TripleEliminate

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge
/-! Transfer from the coherence used by the integer certificate
to any smaller actual coherence. The signs use the same test. -/

variable {β : Type} [Fintype β]
open Mediation.Cell (site cubic indices pop splineError PairTest)

theorem visible {a b e v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 < e)
    (lo : 4*a*b*v^2 ≤ e) (hi : e ≤ 4*a*b) :
    ∃ z, |v| ≤ |z| ∧ |z| ≤ 1 ∧ 2*√(a*b)*z = √e := by
  let d := 2*√(a*b)
  have heq : d^2 = 4*a*b := by
    rw [show d = _ from rfl,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have hd : 0 < d := lt_of_le_of_ne (by unfold d; positivity)
    (by intro h; rw [← h] at heq; nlinarith only [he,hi,heq])
  refine ⟨√e/d,?_,?_,mul_div_cancel₀ _ hd.ne'⟩
  · apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs,sq_abs,div_pow,Real.sq_sqrt he.le,le_div_iff₀ (by positivity),heq,mul_comm]
    exact lo
  · apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs,div_pow,Real.sq_sqrt he.le,div_le_iff₀ (by positivity),heq,one_pow,one_mul]
    exact hi

theorem affine_average (o : Orbit β) (L : Sq β) (x : Axis) (n : ℝ) (m : ℤ)
    (F : ℤ → ℝ) (a b v : ℝ) :
    Cell.axisAverage o L x n m F a b v =
    Cell.axisAverage o L x n m F a b 0 + 2*√(a*b)*v*Cell.common n m F (o.edgeB L x.w) := by
  have hi := common_linear n m F (Cell.axis_cont o L x a b 0)
    (o.edge_cont L x.w) 1 (2*√(a*b)*v)
  rw [one_mul] at hi
  rw [Cell.axisAverage,Cell.axisAverage,← hi]
  congr 1
  funext t
  simp [Cell.axisResponse,Orbit.integrand]

theorem affine_visibility {u v D k x : ℝ} (le : |v| ≤ |u|)
    (pos : |x+u*k| ≤ D) (neg : |x+-u*k| ≤ D) : |x+v*k| ≤ D := by
  rw [neg_mul,← sub_eq_add_neg] at neg
  have h := Cell.signed_sum pos neg
  apply (abs_add_le _ _).trans
  apply le_trans _ h
  rw [abs_mul,abs_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right le (abs_nonneg _)) _

theorem attenuate {ω H n q u v I : ℝ} {m : ℤ} {F : ℤ → ℝ}
    (c : Cell.Checked ω H n m F q u I) (le : |v| ≤ |u|) :
    Cell.Checked ω H n m F q v I := by
  intro α i j P hw r s unit
  let a := pop q
  let b := 1-pop q
  let x := r*Cell.axisAverage P.o P.L P.x n m F a b 0 +
    s*Cell.axisAverage P.o P.R P.y n m F a b 0
  let k := 2*√(a*b)*(r*Cell.common n m F (P.o.edgeB P.L P.x.w) +
    s*Cell.common n m F (P.o.edgeB P.R P.y.w))
  have eq (z : ℝ) : r*Cell.axisAverage P.o P.L P.x n m F a b z +
      s*Cell.axisAverage P.o P.R P.y n m F a b z = x+z*k := by
    rw [affine_average,affine_average P.o P.R P.y]
    unfold x k
    ring
  have hi := c P.phase hw r s unit
  simp only [PairTest.phase,Cell.phase_average] at hi
  rw [eq (-u)] at hi
  rw [eq v]
  apply affine_visibility le _ hi
  rw [← eq u]
  exact c P hw r s unit
end Mediation.Planes
