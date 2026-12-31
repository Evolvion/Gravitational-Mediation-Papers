import Mediation.PlaneLong

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Long interactions are excluded down to u = .147988, strictly
below the manuscript's two upper endpoints. -/

open Mediation.Cell (density)
namespace Mixture
variable (m : Mixture)

theorem long_exp {h u : ℝ} (hh : 25 ≤ h) (hu : 0.147988 ≤ u) :
    3.156*(1+0.045*(h-25)) ≤ exp ((2*u-1/4)*h) := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.1494) 9
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  rw [← sub_add_cancel ((2*u-1/4)*h) 1.1494,add_comm _ (1.1494:ℝ),exp_add]
  apply mul_le_mul (by norm_num; linarith only [he]) _ (by linarith only [hh]) (exp_pos _).le
  apply le_trans _ (add_one_le_exp _)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ h),hh]

theorem long_compare {h u : ℝ} (hh : 25 ≤ h) (hu : 0.147988 ≤ u) :
    1.004*√(π*h) ≤ exp ((2*u-1/4)*h)*(π-8/h) := by
  have hp : 0 < h := by linarith
  have hs : √(π*h) ≤ 1.773*(5+(h-25)/10) := by
    rw [Real.sqrt_mul pi_pos.le]
    exact mul_le_mul (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [pi_lt_d4]⟩)
      (Real.sqrt_le_iff.mpr ⟨by linarith only [hh],by linarith only [sq_nonneg (h-25)]⟩)
      (Real.sqrt_nonneg _) (by norm_num)
  have he : 2.8215 ≤ π-8/h := by
    have hh' : 8/h ≤ 0.32 := (div_le_iff₀ hp).mpr (by linarith)
    linarith only [hh',pi_gt_d4]
  linarith only [hs,hh,mul_le_mul (long_exp hh hu) he (by norm_num) (exp_pos _).le]

theorem long_J {u : ℝ} (hh : 25 ≤ m.h) (hu : 0.147988 ≤ u) :
    1.004*exp (-u*m.h)^2 ≤ m.J := by
  have hp := m.hh
  apply le_trans _ m.J_long
  rw [le_div_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left (long_compare hh hu) (sq_nonneg (exp (-u*m.h)))
  rw [← mul_assoc (exp _^2) (exp _),sq,← exp_add,← exp_add,
    show -u*m.h + -u*m.h + (2*u-1/4)*m.h = -m.h/4 by ring,exp_add] at he
  linarith only [he]

theorem long_small {x : ℝ} (hx : 6.25 ≤ x) : exp (-x) ≤ 0.002 := by
  rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 6.25) 14
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  linarith only [he,exp_le_exp.mpr hx]

theorem long {u : ℝ} (hh : 25 ≤ m.h) (hu : 0.147988 ≤ u) :
    m.Accepts (exp (-u*m.h)) := by
  apply m.sufficient (m.long_J hh hu) (by norm_num) (e:=0.004) (f:=0.99)
  · have he := m.RJ_bound
    rw [neg_div] at he
    apply m.D_le.trans
    linarith only [he,long_small (x:=m.h) (by linarith),
      long_small (x:=m.h/4) (by linarith)]
  · have he : exp (-u*m.h)^2 ≤ 0.002 := by
      rw [sq,← exp_add,neg_mul,← neg_add]
      apply long_small
      nlinarith only [mul_le_mul hu hh (by norm_num) (by linarith : 0 ≤ u)]
    linarith only [mul_le_mul m.R_le he (sq_nonneg _) zero_le_one]
  · norm_num
  · norm_num

end Mixture

theorem raw_long {C D : ℝ} (hc : 1 ≤ C) (hu : 0.147988 ≤ C*D) (r : Run)
    (hh : 25 ≤ scaleH r.loc C) : |score r C D| ≤ 2 := by
  have hd : 0 ≤ D := nonneg_of_mul_nonneg_right (by linarith only [hu]) (zero_lt_one.trans_le hc)
  apply raw_det hc hd _ (by linarith only [hh])
  exact fun m he => m.long (by rw [he]; exact hh) hu

end Mediation.Planes
