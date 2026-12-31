import Mediation.RidgeScore
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Compact truncation of the real Gaussian integral. A linear
majorant for its exponent controls both discarded tails. -/

noncomputable section
namespace Mediation.Ridge
open MeasureTheory Set Real Filter
set_option maxHeartbeats 2400000

theorem g_int : Integrable g volume :=
  integrable_exp_neg_mul_sq (show 0<h by norm_num [h])

theorem exp_tail : exp (-22) ≤ 29/10^11 := by
  have hh : (2.718:ℝ)^22 ≤ exp 22 := by
    have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (by linarith only [Real.exp_one_gt_d9] : (2.718:ℝ) ≤ exp 1) 22
    rw [← Real.exp_nat_mul] at hu
    norm_num at hu ⊢
    exact hu
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  linarith only [hh]

theorem tail_pos : (∫ x in Ioi (3/2:ℝ), g x) ≤ 1/10^11 := by
  have hf : IntegrableOn (fun x : ℝ => exp (-29*x)) (Ioi (3/2)) volume :=
    integrableOn_exp_mul_Ioi (by norm_num : (-29:ℝ) < 0) _
  have he : ∀ x : ℝ, g x ≤ exp (43/2)*exp (-29*x) := by
    intro x
    rw [g,← exp_add,exp_le_exp,h]
    linarith only [sq_nonneg (x-1450/989)]
  apply le_trans (setIntegral_mono_on g_int.integrableOn
    (Integrable.const_mul hf (exp (43/2))) measurableSet_Ioi (fun x _ => he x))
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-29:ℝ)<0),
    show exp (43/2)*(-exp (-29*(3/2))/(-29)) = exp (-22)/29 by
      rw [show (-22:ℝ) = 43/2+ -29*(3/2) by ring,exp_add]; ring]
  linarith only [exp_tail]

theorem tail_neg : (∫ x in Iic (-(3/2):ℝ), g x) ≤ 1/10^11 := by
  rw [← integral_comp_neg_Ioi (3/2) g]
  simp only [g_even]
  exact tail_pos

theorem integrate_bound {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ t, |f t| ≤ 12) :
    Integrable (fun x => g x*f x) volume := by
  apply (g_int.mul_const 12).mono' (g_cont.mul hf).aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,abs_of_pos (g_pos _)]
  exact mul_le_mul_of_nonneg_left (hb t) (g_pos _).le

theorem truncate {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ t, |f t| ≤ 12) :
    (∫ t in (-(3/2):ℝ)..(3/2), g t*f t) - 24/10^11 ≤ ∫ t, g t*f t := by
  have hh := integrate_bound hf hb
  have h₁ := intervalIntegral.integral_Iic_sub_Iic (a:=-(3/2)) (b:=3/2)
    hh.integrableOn hh.integrableOn
  have h₂ := intervalIntegral.integral_Iic_add_Ioi (b:=3/2) hh.integrableOn hh.integrableOn
  have h₃ (s : Set ℝ) (hs : MeasurableSet s) (h : (∫ t in s, g t) ≤ 1/10^11) :
      -(12/10^11) ≤ ∫ t in s, g t*f t := by
    apply le_trans _ (setIntegral_mono_on (g_int.mul_const (-12)).integrableOn hh.integrableOn hs
      (fun t _ => mul_le_mul_of_nonneg_left ((abs_le.mp (hb t)).1) (g_pos _).le))
    rw [integral_mul_const]
    linarith only [h]
  linarith only [h₁,h₂,h₃ _ measurableSet_Ioi tail_pos,h₃ _ measurableSet_Iic tail_neg]

end Mediation.Ridge
