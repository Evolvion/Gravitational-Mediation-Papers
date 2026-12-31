import Mediation.TriplePair

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge
/-! The offset is integrated only after the sum over centers.
This retains the complex spectrum, including its phase cancellations. -/

variable {β : Type} [Fintype β]
open Mediation.Cell (site cubic indices pop splineError PairTest)

theorem cubic_product {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun σ => cubic σ * f σ) := by
  apply (Cell.cubic_cont.mul hf).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_Icc (a:=(-2:ℝ)) (b:=2))
  intro x hx
  rw [Pi.mul_apply,Cell.cubic_support (fun k => hx (Set.Ioc_subset_Icc_self k)),zero_mul]

theorem common_int (n : ℝ) (m : ℤ) (F : ℤ → ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun σ => cubic σ * ∑ j ∈ indices m, F j * f (site n j σ)) := by
  apply cubic_product
  unfold site
  fun_prop

theorem common_linear (n : ℝ) (m : ℤ) (F : ℤ → ℝ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (r s : ℝ) :
    Cell.common n m F (fun t => r*f t+s*g t) =
      r*Cell.common n m F f+s*Cell.common n m F g := by
  rw [Cell.common,Cell.common,Cell.common,← integral_const_mul,← integral_const_mul,
    ← integral_add ((common_int n m F hf).const_mul _) ((common_int n m F hg).const_mul _)]
  apply integral_congr_ae
  filter_upwards with σ
  simp only [mul_add,mul_left_comm _ r,mul_left_comm _ s,Finset.sum_add_distrib,
    ← Finset.mul_sum]

theorem wave_cont (n : ℤ) (S : Finset ℤ) (K : ℤ → ℝ) (ν : ℝ) :
    Continuous (wave n S K ν) := by
  unfold wave site rot
  fun_prop

theorem wave_int (n : ℤ) (S : Finset ℤ) (K : ℤ → ℝ) (ν : ℝ) (w : ℂ) :
    Integrable (fun σ => w*((cubic σ:ℂ)*wave n S K ν σ)) := by
  apply Integrable.const_mul
  apply ((Complex.continuous_ofReal.comp Cell.cubic_cont).mul (wave_cont n S K ν)).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_Icc (a:=(-2:ℝ)) (b:=2))
  intro x hx
  simp only [Pi.mul_apply,Function.comp_apply,Cell.cubic_support (fun k => hx (Set.Ioc_subset_Icc_self k)),
    Complex.ofReal_zero,zero_mul]

theorem integrate_wave {n m : ℤ} {F f : ℤ → ℝ} {S : Finset ℤ} {ν d s : ℝ}
    {w : ℂ} {g : ℝ → ℝ} (hg : Continuous g) (h : ∀ σ,
    2*(∑ j ∈ indices m, F j*g (site n j σ)) ≤ d+s^2*(w*wave n S f ν σ).re) :
    2*Cell.common n m F g ≤ d+s^2*(‖w‖*‖spectrum n S f ν‖) := by
  have hw : Integrable (fun σ => (w*((cubic σ:ℂ)*wave n S f ν σ)).re) :=
    (wave_int n S f ν w).re
  have hw' : (∫ σ, (w*((cubic σ:ℂ)*wave n S f ν σ)).re) =
      (w*spectrum n S f ν).re := by
    refine (integral_re (wave_int n S f ν w)).trans ?_
    rw [integral_const_mul]
    rfl
  have hb : (w*spectrum n S f ν).re ≤ ‖w‖*‖spectrum n S f ν‖ := by
    rw [← norm_mul]
    exact Complex.re_le_norm _
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) _)
  rw [← hw',Cell.common,← integral_const_mul]
  have hd : (∫ σ, cubic σ * d) = d := by rw [integral_mul_const,Cell.cubic_mass,one_mul]
  rw [← hd,← integral_const_mul,← integral_add (Cell.cubic_int.mul_const d) (hw.const_mul _)]
  refine integral_mono ((common_int _ _ _ hg).const_mul _) ((Cell.cubic_int.mul_const _).add
    (hw.const_mul _)) (fun σ => ?_)
  rw [mul_left_comm w,Complex.re_ofReal_mul]
  have hp := Cell.cubic_nonneg σ
  linear_combination cubic σ * h σ
end Mediation.Planes
