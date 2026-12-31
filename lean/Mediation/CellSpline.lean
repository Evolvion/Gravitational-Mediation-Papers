import Mediation.CellWeights
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Full finite positive spline quadrature, with scale restored.
No approximation to a function or its derivatives is assumed. The
numerical hypotheses concern just the cutoff and the rounded weights. -/

noncomputable section
namespace Mediation.Cell
open MeasureTheory Real Set
set_option maxHeartbeats 1500000

variable {d h n : ℝ} {m : ℤ} {F : ℤ → ℝ}

theorem Weights.inside (w : Weights d m F) :
    (∫ x in window m, |density d x - synth (indices m) F x|) ≤ 49/10*d^2+7*pad := by
  let G := exactSpline d (lowerKnot m) (upperKnot m)
  have f := density_int w.range.pos
  have g : Integrable G := synth_int _ _
  have i := synth_int (indices m) F
  have l : Integrable (fun x => |G x - density d x|) := (g.sub f).abs
  have r : Integrable (fun x => |synth (indices m) F x - G x|) := (i.sub g).abs
  have e : (∫ x in window m, |G x - density d x|) ≤ 49/10*d^2 := by
    have a := exact_integral w.range.sides.1 w.range.sides.2 w.range.order w.range.pos
    rw [intervalIntegral.integral_of_le (knot_mono w.range.order)] at a
    exact a
  calc
    _ ≤ ∫ x in window m, |G x - density d x| + |synth (indices m) F x - G x| := by
      apply setIntegral_mono (f.sub i).abs.integrableOn (l.add r).integrableOn
      intro x
      change |density d x - synth (indices m) F x| ≤
        |G x - density d x| + |synth (indices m) F x - G x|
      rw [abs_sub_comm,add_comm]
      exact abs_sub_le _ _ _
    _ ≤ _ := by
      rw [integral_add l.integrableOn r.integrableOn]
      exact add_le_add e ((setIntegral_le_integral r
        (Filter.Eventually.of_forall (fun _ => abs_nonneg _))).trans w.global_rounding)

theorem Weights.outside (w : Weights d m F) :
    (∫ x in (window m)ᶜ, |density d x - synth (indices m) F x|) ≤ pad := by
  have f := density_int w.range.pos
  have i := synth_int (indices m) F
  have p := w.range.pos
  have q : 0 < d/16 := by positivity
  have g := (density_int q).const_mul pad
  calc
    _ ≤ ∫ x in (window m)ᶜ, pad*density (d/16) x := by
      apply setIntegral_mono_on (f.sub i).abs.integrableOn g.integrableOn
        (MeasurableSet.compl measurableSet_Ioc)
      intro x hx
      change |density d x - synth (indices m) F x| ≤ _
      rw [synth_vanish F hx,sub_zero,abs_of_nonneg (density_nonneg _ _)]
      exact w.range.outside hx
    _ ≤ ∫ x, pad*density (d/16) x := setIntegral_le_integral g
      (Filter.Eventually.of_forall (fun _ => mul_nonneg pad_pos.le (density_nonneg _ _)))
    _ = pad := by rw [integral_const_mul,density_one q,mul_one]

theorem Weights.scaled (w : Weights d m F) :
    (∫ x, |density d x - synth (indices m) F x|) ≤ 49/10*d^2+8*pad := by
  have i : Integrable (fun x => |density d x - synth (indices m) F x|) :=
    ((density_int w.range.pos).sub (synth_int _ _)).abs
  rw [← integral_add_compl (s:=window m) measurableSet_Ioc i]
  linarith only [w.inside,w.outside]

theorem density_scaled (hh : 0 < h) (hn : 0 < n) (x : ℝ) :
    density h (x/n) = n*density (h/n^2) x := by
  have e : √(h/n^2/π) = √(h/π)/n := by
    rw [show h/n^2/π=(h/π)/n^2 by ring,sqrt_div (x:=h/π) (by positivity) (n^2),
      sqrt_sq hn.le]
  unfold density
  rw [e,show -h*(x/n)^2=-(h/n^2)*x^2 by ring]
  field_simp

def spline (n : ℝ) (m : ℤ) (F : ℤ → ℝ) (t : ℝ) := n*synth (indices m) F (n*t)
def splineError (h n : ℝ) := 5*h^2/n^4+1/10^12

theorem spline_explicit (hn : 0 < n) (m : ℤ) (F : ℤ → ℝ) (t : ℝ) :
    spline n m F t = ∑ j ∈ indices m, n*F j*cubic (n*(t-knot j/n)) := by
  rw [spline,synth,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_sub,mul_div_cancel₀ _ hn.ne']
  ring

theorem Weights.positive_spline (w : Weights d m F) (hn : 0 < n) (t : ℝ) :
    0 ≤ spline n m F t := by
  rw [spline_explicit hn]
  exact Finset.sum_nonneg (fun j hj => mul_nonneg
    (mul_nonneg hn.le (w.positive j hj)) (cubic_nonneg _))

theorem Weights.error (w : Weights (h/n^2) m F) :
    (∫ x, |density (h/n^2) x - synth (indices m) F x|) ≤ splineError h n := by
  apply w.scaled.trans
  rw [splineError,pad,div_pow,← pow_mul,mul_div_assoc (5:ℝ)]
  norm_num
  linarith only [show 0 ≤ h^2/n^4 by positivity]

theorem Weights.spline_L1 (w : Weights (h/n^2) m F) (hh : 0 < h) (hn : 0 < n) :
    (∫ t, |density h t - spline n m F t|) ≤ splineError h n := by
  have e := Measure.integral_comp_div (fun t => |density h t - spline n m F t|) n
  simp only [spline,density_scaled hh hn,mul_div_cancel₀ _ hn.ne',← mul_sub,abs_mul,
    abs_of_pos hn,integral_const_mul,smul_eq_mul] at e
  exact (mul_left_cancel₀ hn.ne' e.symm).trans_le w.error

end Mediation.Cell
