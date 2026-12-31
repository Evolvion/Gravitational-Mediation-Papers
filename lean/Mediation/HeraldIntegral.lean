import Mediation.HeraldSlope
import Mathlib.Analysis.Calculus.MeanValue

/-! Regularity of the second barrier in u=t², including the balanced
point. The globally continuous extension only serves differentiation.
On 0 ≤ t ≤ 1/2 the primitive agrees with the manuscript exactly. -/

noncomputable section
namespace Mediation.Herald
open Real Set Mediation.Limits Filter Topology
set_option maxHeartbeats 2600000

def integrand (u : ℝ) := 1/(2*Q (min (√u) (1/2)))
def accumulate (u : ℝ) := ∫ v in (0:ℝ)..u, integrand v

theorem clip_mem (u : ℝ) : min (√u) (1/2) ∈ Icc (0:ℝ) (1/2) :=
  ⟨le_min (sqrt_nonneg _) (by norm_num),min_le_right _ _⟩

theorem integrand_cont : Continuous integrand := by
  apply continuous_const.div
  · unfold Q
    fun_prop
  · exact fun u => (mul_pos (by norm_num) (q_pos (clip_mem u))).ne'

theorem accumulate_deriv (u : ℝ) : HasDerivAt accumulate (integrand u) u :=
  intervalIntegral.integral_hasDerivAt_right (integrand_cont.intervalIntegrable _ _)
    (integrand_cont.stronglyMeasurableAtFilter _ _) integrand_cont.continuousAt

theorem accumulate_cont : Continuous accumulate :=
  continuous_iff_continuousAt.mpr fun u => (accumulate_deriv u).continuousAt

theorem accumulate_zero : accumulate 0 = 0 := by simp [accumulate]

theorem accumulate_sq {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    HasDerivAt (fun v => accumulate (v^2)) (t/Q t) t := by
  have h := (accumulate_deriv (t^2)).comp t (hasDerivAt_pow 2 t)
  convert h using 1
  · rfl
  simp only [integrand,sqrt_sq ht.1,min_eq_left ht.2,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem recover {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    accumulate (t^2) = primitive t := by
  have a (x) (hx : x ∈ Icc (0:ℝ) (1/2)) := accumulate_sq hx
  have b (x) (hx : x ∈ Icc (0:ℝ) (1/2)) := primitive_deriv hx
  exact eq_of_has_deriv_right_eq (f':=fun x => x/Q x)
    (fun x hx => (a x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (fun x hx => (b x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (fun x hx => (a x hx).continuousAt.continuousWithinAt)
    (fun x hx => (b x hx).continuousAt.continuousWithinAt)
    (by simp [accumulate_zero,primitive]) t ht

theorem accumulate_quarter : accumulate (1/4) = gain := by
  rw [show (1:ℝ)/4=(1/2)^2 by norm_num,recover (by norm_num),primitive_half]

theorem accumulate_lower {u v : ℝ} (h : u ≤ v) :
    (v-u)/12 ≤ accumulate v - accumulate u := by
  have e := intervalIntegral.integral_add_adjacent_intervals
    (integrand_cont.intervalIntegrable 0 u (μ:=MeasureTheory.volume))
    (integrand_cont.intervalIntegrable u v)
  have f : ∀ x ∈ Icc u v, (1:ℝ)/12 ≤ integrand x := by
    intro x _
    have p := q_pos (clip_mem x)
    rw [integrand,le_div_iff₀ (by positivity)]
    linarith only [q_range (clip_mem x)]
  have l := intervalIntegral.integral_mono_on h
    (continuous_const.intervalIntegrable _ _ (μ:=MeasureTheory.volume))
    (integrand_cont.intervalIntegrable _ _) f
  rw [intervalIntegral.integral_const,smul_eq_mul] at l
  unfold accumulate
  linarith only [e,l]

theorem accumulate_mono : Monotone accumulate := by
  intro u v h
  linarith only [h,accumulate_lower h]

theorem artanh_deriv {s : ℝ} (hs : s ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt artanh (1/(1-s^2)) s := by
  have p := sub_pos.mpr hs.2
  have q : 0 < 1+s := by linarith only [hs.1]
  have h : HasDerivAt (fun t => (1+t)/(1-t)) ((1*(1-s)-(1+s)*(-1))/(1-s)^2) s :=
    ((hasDerivAt_id' s).const_add 1).div ((hasDerivAt_id' s).const_sub 1) p.ne'
  have r := (h.log (div_pos q p).ne').const_mul (1/2)
  have e : artanh =ᶠ[𝓝 s] (fun t => 1/2*log ((1+t)/(1-t))) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht using
      artanh_eq_half_log (Ioo_subset_Icc_self ht)
  convert r.congr_of_eventuallyEq e using 1
  rw [show 1-s^2 = (1-s)*(1+s) by ring]
  field_simp
  ring

theorem odds_three : odds s3 = lambda3 := by
  have p : 0 < lambda3+1 := by linarith only [lambda_interval]
  rw [odds,s3]
  field_simp
  ring

theorem gain_level {s t : ℝ} (hs : s ∈ Ioo (-1:ℝ) 1) (ht : t ∈ Icc (0:ℝ) (1/2))
    (h : artanh s4 ≤ artanh s + accumulate (t^2)) :
    1.85 ≤ odds s ∧ level t ≤ (odds s)^2 := by
  have s4e : artanh s4 = artanh s3 + gain := by rw [s4,artanh_tanh]
  have e := accumulate_lower (show t^2 ≤ 1/4 by nlinarith only [ht.1,ht.2])
  rw [accumulate_quarter] at e
  have k : (1-2*t)/48 ≤ artanh s-artanh s3 := by
    linarith only [e,h,s4e,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have op : 0 < odds s := div_pos (by linarith only [hs.1]) (sub_pos.mpr hs.2)
  have lp : 0 < lambda3 := by linarith only [lambda_interval]
  have al : artanh s3 = 1/2*log lambda3 := by
    rw [← odds_three]; exact artanh_eq_half_log ⟨by linarith only [rank_three],
      by linarith only [rank_three]⟩
  have au : artanh s = 1/2*log (odds s) := artanh_eq_half_log (Ioo_subset_Icc_self hs)
  rw [al,au] at k
  have logbound := log_le_sub_one_of_pos (div_pos (sq_pos_of_pos op) (sq_pos_of_pos lp))
  rw [log_div (sq_pos_of_pos op).ne' (sq_pos_of_pos lp).ne',log_pow,log_pow] at logbound
  norm_num only [Nat.cast_ofNat] at logbound
  have lb : 1+(1-2*t)/12 ≤ (odds s)^2/lambda3^2 := by linarith only [k,logbound]
  rw [le_div_iff₀ (sq_pos_of_pos lp)] at lb
  have sq : 3 ≤ lambda3^2 := by rw [lambda_sq]; linarith only [radicals]
  have u : level t ≤ (odds s)^2 := by
    unfold level
    linarith only [lb,mul_le_mul_of_nonneg_left sq (show 0 ≤ 1-2*t by linarith only [ht.2])]
  exact ⟨le_of_sq_le_sq ((level_min ht).trans u) op.le,u⟩

end Mediation.Herald
