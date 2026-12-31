import Mediation.TripleVisibility

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge
/-! A real matrix certificate implies the full finite two-axis test,
uniformly over all finite Bob dimensions, binary effects and unit directions. -/

variable {β : Type} [Fintype β]
open Mediation.Cell (site cubic indices pop splineError PairTest)

variable [DecidableEq β]

namespace MatrixTest
variable {ω H q v I e η : ℝ} {n m : ℤ} {F : ℤ → ℝ} {b : ℤ → Triple}
    (h : MatrixTest ω H n m F b q v I e η)
include h

theorem directional (P : PairTest β) (hw : ω ≤ P.o.ω)
    {r s : ℝ} (unit : r^2+s^2=1)
    {z : ℝ} (hz : |z| ≤ 1) (he : 2*√(Cell.pop q*(1-Cell.pop q))*z = √e) :
    r*Cell.axisAverage P.o P.L P.x n m F (Cell.pop q) (1-Cell.pop q) z +
    s*Cell.axisAverage P.o P.R P.y n m F (Cell.pop q) (1-Cell.pop q) z ≤
    Cell.margin H n I := by
  obtain ⟨f⟩ := frame_exists P.orthogonal
  let M := f.responses P.hl P.hr unit
  let a := Cell.pop q
  let b' := 1-Cell.pop q
  let l := Cell.axisResponse P.o P.L P.x a b' z
  let k := Cell.axisResponse P.o P.R P.y a b' z
  have hc : Continuous l := Cell.axis_cont _ _ _ _ _ _
  have hd : Continuous k := Cell.axis_cont _ _ _ _ _ _
  have ha := Cell.pop_nonneg q
  have hb := (Cell.complement_pos q).le
  have hm : Cell.pop q+(1-Cell.pop q) = 1 := by ring
  have eq : f.reply P.o M a b' (√e) = fun t => r*l t+s*k t := by
    funext t
    rw [← he]
    exact f.reply_eq P.o P.hl P.hr unit _ _ _ _
  rw [Cell.axisAverage,Cell.axisAverage,← common_linear _ _ _ hc hd,← eq]
  apply h.average P.o hw M f
  · intro t
    rw [eq]
    apply (le_abs_self _).trans
    apply (Cell.unit_pair unit (Cell.single_spin P.o P.x P.hl ha hb hm hz t)
      (Cell.single_spin P.o P.y P.hr ha hb hm hz t)).trans
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  · rw [eq]
    exact (hc.const_mul r).add (hd.const_mul s)

theorem checked : Cell.Checked ω H n m F q v I := by
  obtain ⟨z,le,hz,he⟩ := visible (Cell.pop_nonneg q) (Cell.complement_pos q).le
    h.live h.lower h.upper
  refine attenuate ?_ le
  intro α i j P hw r s unit
  apply abs_le.mpr
  refine ⟨?_,h.directional P hw unit hz he⟩
  have hu : (-r)^2+(-s)^2=1 := by rw [neg_sq,neg_sq,unit]
  have hi := h.directional P hw hu hz he
  rw [neg_mul,neg_mul,← neg_add] at hi
  exact neg_le.mp hi

end MatrixTest
end Mediation.Planes
