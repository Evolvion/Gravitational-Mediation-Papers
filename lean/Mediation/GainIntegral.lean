import Mediation.Limits
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The integral in Theorem 2 is evaluated here, independently of numerical
quadrature. Q is the exact function used in the full-rank barrier. -/

noncomputable section
namespace Mediation.Limits
open Real Set
set_option maxHeartbeats 2400000

def Q (t : ℝ) := (2-t)/(1-1/√2)-1-2*t^2

theorem factor (t : ℝ) : Q t = 2*(p-t)*(q+t) := by
  have r := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have s := sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hi : 1/(1-1/√2) = 2+√2 := by
    have hr : 1 < √2 := by nlinarith [sqrt_nonneg (2:ℝ)]
    have h : 0 < 1-1/√2 := by
      exact sub_pos.mpr ((div_lt_one (by positivity)).mpr hr)
    rw [div_eq_iff h.ne']
    field_simp
    linarith only [r]
  have prod : p*q = 3/2+√2 := by
    unfold p q
    linear_combination ((2+√2)^2/16)*s + (1/4)*r
  have diff : p-q = -(2+√2)/2 := by unfold p q; ring
  unfold Q
  rw [show (2-t)/(1-1/√2) = (2-t)*(1/(1-1/√2)) by ring,hi]
  linear_combination -2 * prod - (2*t) * diff

theorem q_pos {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) : 0 < Q t := by
  rw [factor]
  exact mul_pos (mul_pos (by norm_num) (by linarith only [pq,ht.2]))
    (by linarith only [pq,ht.1])

def primitive (t : ℝ) :=
  (p * (log p - log (p-t)) - q * (log (q+t)-log q))/(2*(p+q))

theorem primitive_deriv {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    HasDerivAt primitive (t/Q t) t := by
  have h1 : 0 < p-t := by linarith only [pq,ht.2]
  have h2 : 0 < q+t := by linarith only [pq,ht.1]
  have h3 : 0 < p+q := by linarith only [pq]
  have a := ((((hasDerivAt_id' t).const_sub p).log h1.ne').const_sub (log p)).const_mul p
  have b := ((((hasDerivAt_id' t).const_add q).log h2.ne').sub_const (log q)).const_mul q
  convert (a.sub b).div_const (2*(p+q)) using 1
  · rfl
  rw [factor]
  field_simp
  ring

theorem primitive_half : primitive (1/2) = gain := by
  have hp : 0 < p := by linarith only [pq]
  have hq : 0 < q := by linarith only [pq]
  have hu : 0 < p-1/2 := by linarith only [pq]
  have hv : 0 < q+1/2 := by linarith only [pq]
  have hl : 1 < 4*p-1 := by linarith only [pq]
  have hr : 1 < 4*q+1 := by linarith only [pq]
  have sub (x : ℝ) (hx : 1 < x) : 1/x ∈ Icc (-1:ℝ) 1 := by
    have h : 0 < x := by linarith
    exact ⟨by linarith [one_div_pos.mpr h],(div_le_one h).mpr hx.le⟩
  have eq1 : (1+1/(4*p-1))/(1-1/(4*p-1)) = p/(p-1/2) := by
    have hn : 0 < 1-1/(4*p-1) := sub_pos.mpr ((div_lt_one (by linarith)).mpr hl)
    have h : 0 < 4*p-1 := by linarith
    rw [div_eq_div_iff hn.ne' hu.ne']
    field_simp
    ring
  have eq2 : (1+1/(4*q+1))/(1-1/(4*q+1)) = (q+1/2)/q := by
    have hn : 0 < 1-1/(4*q+1) := sub_pos.mpr ((div_lt_one (by linarith)).mpr hr)
    have h : 0 < 4*q+1 := by linarith
    rw [div_eq_div_iff hn.ne' hq.ne']
    field_simp
    ring
  rw [gain,artanh_eq_half_log (sub _ hl),artanh_eq_half_log (sub _ hr),eq1,eq2,
    log_div hp.ne' hu.ne',log_div hv.ne' hq.ne',primitive]
  have hpq : 0 < p+q := by linarith
  field_simp

theorem integrable_gain : ContinuousOn (fun t => t / Q t) (Icc (0:ℝ) (1/2)) := by
  apply continuousOn_id.div
  · unfold Q
    fun_prop
  · exact fun _ ht => (q_pos ht).ne'

theorem integral_value : (∫ t in (0:ℝ)..1/2, t/Q t) = gain := by
  have hi : IntervalIntegrable (fun t => t / Q t) MeasureTheory.volume 0 (1/2) :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num) integrable_gain
  have h (t) (ht : t ∈ uIcc (0:ℝ) (1/2)) : HasDerivAt primitive (t/Q t) t := by
    rw [uIcc_of_le (by norm_num)] at ht
    exact primitive_deriv ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hi, primitive_half]
  simp [primitive]

theorem defining_equation :
    artanh s4 = artanh s3 + ∫ t in (0:ℝ)..1/2, t/Q t := by
  rw [integral_value, s4, artanh_tanh]

/-- From the barrier inequality to the universal terminal value. -/
theorem gain_ceiling {s t : ℝ} (hs : s ∈ Ioo (-1:ℝ) 1) (ht : t ∈ Icc (0:ℝ) (1/2))
    (barrier : artanh s - artanh s3 ≤ ∫ v in t..1/2, v/Q v) : s ≤ s4 := by
  have h1 := (integrable_gain.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc
    ht.1 (μ:=MeasureTheory.volume)
  have h2 := (integrable_gain.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc
    ht.2 (μ:=MeasureTheory.volume)
  have h3 := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hp : 0 ≤ ∫ v in (0:ℝ)..t, v/Q v := intervalIntegral.integral_nonneg ht.1
    (fun _ hx => div_nonneg hx.1 (q_pos ⟨hx.1,hx.2.trans ht.2⟩).le)
  apply (artanh_le_artanh_iff hs ⟨neg_one_lt_tanh _,tanh_lt_one _⟩).mp
  change artanh s ≤ artanh s4
  rw [defining_equation]
  linarith only [barrier,h3,hp]

end Mediation.Limits
