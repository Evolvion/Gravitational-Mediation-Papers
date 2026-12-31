import Mediation.CellTaylor

/-! Compact cardinal cubic B-spline, in centered positive-part form.
All formulas on the closed unit cell also hold at the knots. -/

noncomputable section
namespace Mediation.Cell
open MeasureTheory Real Set
set_option maxHeartbeats 1500000

def cubic (x : ℝ) := ((max 0 (2-|x|))^3 - 4*(max 0 (1-|x|))^3)/6

theorem cubic_cont : Continuous cubic := by unfold cubic; fun_prop

theorem cubic_zero {x : ℝ} (h : 2 ≤ |x|) : cubic x = 0 := by
  rw [cubic,max_eq_left (by linarith only [h]),max_eq_left (by linarith only [h])]
  norm_num

theorem cubic_nonneg (x : ℝ) : 0 ≤ cubic x := by
  unfold cubic
  apply div_nonneg _ (by norm_num)
  apply sub_nonneg.mpr
  rcases le_total |x| 1 with h|h
  · rw [max_eq_right (by linarith only [h]),max_eq_right (by linarith only [h])]
    have p : 0 ≤ 1 - |x| := sub_nonneg.mpr h
    have e : 2*(1-|x|) ≤ 2-|x| := by linarith only [abs_nonneg x]
    linarith only [pow_le_pow_left₀ (by positivity) e 3,pow_nonneg p 3]
  · rw [max_eq_left (sub_nonpos.mpr h)]
    simp only [zero_pow (by decide : 3 ≠ 0),mul_zero]
    positivity

theorem cubic_support {x : ℝ} (hx : x ∉ Ioc (-2:ℝ) 2) : cubic x = 0 := by
  apply cubic_zero
  by_contra! h
  exact hx (abs_lt.mp h |>.imp_right le_of_lt)

theorem cubic_int : Integrable cubic := by
  apply cubic_cont.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_Icc (a:=(-2:ℝ)) (b:=2))
  exact fun _ hx => cubic_support (fun h => hx (Ioc_subset_Icc_self h))

theorem cubic_left {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : cubic (x+1) = (1-x)^3/6 := by
  rw [cubic,abs_of_nonneg (by linarith only [h.1]),max_eq_right (by linarith only [h.2]),
    max_eq_left (by linarith only [h.1])]
  ring

theorem cubic_first {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : cubic x = (4-6*x^2+3*x^3)/6 := by
  rw [cubic,abs_of_nonneg h.1,max_eq_right (by linarith only [h.2]),
    max_eq_right (by linarith only [h.2])]
  ring

theorem cubic_second {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    cubic (x-1) = (1+3*x+3*x^2-3*x^3)/6 := by
  rw [cubic,abs_of_nonpos (by linarith only [h.2]),max_eq_right (by linarith only [h.1]),
    max_eq_right (by linarith only [h.1])]
  ring

theorem cubic_right {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : cubic (x-2) = x^3/6 := by
  rw [cubic,abs_of_nonpos (by linarith only [h.2]),max_eq_right (by linarith only [h.1]),
    max_eq_left (by linarith only [h.2])]
  ring

theorem cubic_unity {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    cubic (x-2) + cubic (x-1) + cubic x + cubic (x+1) = 1 := by
  rw [cubic_right h,cubic_second h,cubic_first h,cubic_left h]
  ring

theorem cubic_mass : (∫ x, cubic x) = 1 := by
  have i (c : ℝ) : IntervalIntegrable (fun x => cubic (x-c)) volume 0 1 :=
    (cubic_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have j : IntervalIntegrable (fun x => cubic (x+1)) volume 0 1 :=
    (cubic_cont.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  have c (a b : ℝ) := cubic_cont.intervalIntegrable a b (μ:=volume)
  have e : (∫ x in (0:ℝ)..1, cubic (x-2) + cubic (x-1) + cubic x + cubic (x+1)) = 1 := by
    calc
      _ = ∫ _ in (0:ℝ)..1, (1:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
        exact fun _ h => cubic_unity h
      _ = 1 := by simp
  rw [intervalIntegral.integral_add (((i 2).add (i 1)).add (c 0 1)) j,
    intervalIntegral.integral_add ((i 2).add (i 1)) (c 0 1),
    intervalIntegral.integral_add (i 2) (i 1),
    intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_comp_add_right] at e
  norm_num at e
  rw [intervalIntegral.integral_add_adjacent_intervals (c _ _) (c _ _),
    intervalIntegral.integral_add_adjacent_intervals (c _ _) (c _ _),
    intervalIntegral.integral_add_adjacent_intervals (c _ _) (c _ _),
    intervalIntegral.integral_of_le (by norm_num),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx => cubic_support hx)] at e
  exact e

end Mediation.Cell
