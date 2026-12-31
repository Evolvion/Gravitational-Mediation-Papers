import Mediation.ScalarAverage

/-! Integrated energy and the orthogonal-plane identity. The complex
second harmonic has combined amplitude exactly x.z² + y.z². This
avoids rotating the pair of axes and splitting off a degenerate case. -/

noncomputable section
namespace Mediation.Planes.ScalarTest
open scoped Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory Matrix Mediation.Field Mediation.Overlap
open Mediation.Twin Mediation.Ridge
open Mediation.Cell (site cubic indices pop splineError)
set_option maxHeartbeats 2400000

variable {ω h q v I : ℝ} {n m : ℤ} {F g : ℤ → ℝ}
variable {β : Type} [Fintype β]

theorem axis_energy [DecidableEq β] (w : ScalarTest ω h n m F g q v I) (o : Orbit β)
    {B : Sq β} (hb : Binary B) (x : Axis) :
    Cell.axisAverage o B x n m F (pop q) (1-pop q) v ^ 2 ≤
      baseline n m F g q (amplitude q v) x +
      amplitude q v ^ 2*(x.w^2*doubleCoef o n m F g).re +
      2*amplitude q v*x.z*(x.w*singleCoef o n m F g q).re := by
  let r := amplitude q v
  let s := avg (observed o B x n m F q r)
  have e := avg_mono ((observed_cont o B x n m F q r).const_mul (2*s))
    ((estimate_cont o x n m F g q r).add (continuous_const (y:=s^2)))
    (w.weighted o hb x r s)
  change avg (fun σ => 2*s*observed o B x n m F q r σ) ≤
    avg (fun σ => estimate o x n m F g q r σ+s^2) at e
  rw [avg_scale,avg_add (estimate_cont _ _ _ _ _ _ _ _) continuous_const,
    estimate_avg,avg_const] at e
  change s^2 ≤ baseline n m F g q r x + r^2*(x.w^2*doubleCoef o n m F g).re +
    2*r*x.z*(x.w*singleCoef o n m F g q).re
  change 2*s*s ≤ _+s^2 at e
  linarith only [e]

theorem double_norm {x y : Axis} (ho : Perp x y) :
    ‖x.w^2+y.w^2‖ = x.z^2+y.z^2 := by
  have e : ‖x.w^2+y.w^2‖^2 = (‖x.w‖^2-‖y.w‖^2)^2 +
      4*(x.w.re*y.w.re+x.w.im*y.w.im)^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply]
    simp only [pow_two,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    ring
  have a : ‖x.w‖^2-‖y.w‖^2 = y.z^2-x.z^2 := by linarith only [x.unit,y.unit]
  have b : x.w.re*y.w.re+x.w.im*y.w.im = -x.z*y.z := by
    unfold Perp at ho
    linarith only [ho]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [e,a,b]
  ring

theorem double_bound (o : Orbit β) {x y : Axis} (ho : Perp x y)
    (n m : ℤ) (F g : ℤ → ℝ) :
    ((x.w^2+y.w^2)*doubleCoef o n m F g).re ≤
      (x.z^2+y.z^2) * ‖spectrum n (middle n m) (O n F g) (2*o.ω)‖ := by
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,double_norm ho,doubleCoef,norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (γ₂_bound o))
    (by positivity)

theorem single_bound (o : Orbit β) (u : ℂ) (n m : ℤ) (F g : ℤ → ℝ) (q : ℝ) :
    |(u*singleCoef o n m F g q).re| ≤
      ‖u‖ * ‖spectrum n (indices m) (D n F g q) o.ω‖ := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,singleCoef,norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) o.γ_bound)
    (norm_nonneg _)

theorem pair_energy [DecidableEq β] (w : ScalarTest ω h n m F g q v I) (P : Cell.PairTest β) :
    let a := P.x.z^2+P.y.z^2
    let r := amplitude q v
    let c := (P.x.z:ℂ)*P.x.w+(P.y.z:ℂ)*P.y.w
    P.energy n m F q v ≤ a*Z n m F g q + r^2*(2-a)*W n m F g +
      r^2*((P.x.w^2+P.y.w^2)*doubleCoef P.o n m F g).re +
      2*r*(c*singleCoef P.o n m F g q).re := by
  dsimp only [Cell.PairTest.energy]
  rw [add_mul,add_mul (P.x.w^2),add_mul ((P.x.z:ℂ)*P.x.w)]
  simp only [mul_assoc (P.x.z:ℂ),mul_assoc (P.y.z:ℂ),Complex.add_re,Complex.re_ofReal_mul]
  have a := w.axis_energy P.o P.hl P.x
  have b := w.axis_energy P.o P.hr P.y
  unfold baseline at a b
  linear_combination a + b + (amplitude q v ^ 2*W n m F g)*P.x.unit +
    (amplitude q v ^ 2*W n m F g)*P.y.unit

end Mediation.Planes.ScalarTest
