import Mediation.HeraldSecond
import Mediation.HeraldIntegral

/-! Any positive tilt of the gain functional can be increased by a
finite-ℓ step at positive t. The ideal direction is computed first,
then continuity selects a finite control before choosing the duration. -/

noncomputable section
namespace Mediation.Herald
open Real Mediation.Limits Filter Set Topology
set_option maxHeartbeats 3200000

def optimal (t : ℝ) := (√2-1)*t/span t
def tilt (a : ℝ) (p : Plane) := artanh p.1 + primitive p.2 - a*p.2
def tiltRate (a s t q e : ℝ) :=
  speedTwo s t q e/(1-s^2) + (t/Q t-a)*speedT t q e

theorem optimal_range {t : ℝ} (ht : t ∈ Ioc (0:ℝ) (1/2)) :
    0 < optimal t ∧ (optimal t)^2 ≤ 1 := by
  have sp := span_range (Ioc_subset_Icc_self ht)
  have p : 0 < span t := by linarith only [sp]
  have r : 0 < √2-1 := by linarith only [radicals]
  have q : 0 < optimal t := div_pos (mul_pos r ht.1) p
  have upper : optimal t ≤ 1 := (div_le_one p).mpr (by
    linarith only [sp,radicals,mul_le_mul_of_nonneg_left ht.2 r.le])
  exact ⟨q,by nlinarith only [q,upper]⟩

theorem choose_optimal {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    span t*optimal t = (√2-1)*t :=
  mul_div_cancel₀ _ (by linarith only [span_range ht])

theorem ideal_s (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    speedTwo s t (optimal t) 0 = (1-s^2)*t*optimal t*(2-√2) := by
  unfold speedTwo
  linear_combination -(1-s^2)*optimal t*(choose_optimal ht)

theorem ideal_t {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    speedT t (optimal t) 0 = -Q t * optimal t*(2-√2) := by
  have r := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have p : 0 < w₀ := by linarith only [w_range]
  have h : 1/w₀ = 2+√2 := by
    rw [div_eq_iff p.ne']
    unfold w₀
    linarith only [r]
  have q : Q t+(1+4*t)*t/2 = 3*span t*(3/2+√2) := by
    rw [Q,← w_eq,span,show (2-t)/w₀ = (2-t)*(1/w₀) by ring,h]
    ring
  have e : (3/2+√2)*(√2-1)*(2-√2) = √2/2 := by linear_combination (3/2-√2)*r
  have k : (Q t+(1+4*t)*t/2)*optimal t*(2-√2) = 3*t*√2/2 := by
    rw [q]
    linear_combination 3*(3/2+√2)*(2-√2)*(choose_optimal ht) + 3*t*e
  rw [speedT,choose_optimal ht]
  linarith only [k]

theorem finite_tilt {s t a : ℝ} (hs : 0 ≤ s) (hu : s < 1)
    (ht : t ∈ Ioc (0:ℝ) (1/2)) (ha : 0 < a) :
    ∃ e ∈ Ioo (0:ℝ) 1, 0 < speedTwo s t (optimal t) e ∧ speedT t (optimal t) e < 0 ∧
      0 < tiltRate a s t (optimal t) e ∧ tiltRate (-a) s t (optimal t) e < 0 := by
  have k := Ioc_subset_Icc_self ht
  have r : 0 < 2-√2 := by linarith only [radicals]
  have p := (optimal_range ht).1
  have tp := ht.1
  have qp := q_pos k
  have sp : 0 < 1-s^2 := by nlinarith only [hs,hu]
  have ds : 0 < speedTwo s t (optimal t) 0 := by rw [ideal_s s k]; positivity
  have dt : speedT t (optimal t) 0 < 0 := by
    rw [ideal_t k]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos qp) p) r
  have val : tiltRate a s t (optimal t) 0 = a*Q t*optimal t*(2-√2) := by
    rw [tiltRate,ideal_s s k,ideal_t k]
    field_simp
    ring
  have h : 0 < tiltRate a s t (optimal t) 0 := by rw [val]; positivity
  have neg : tiltRate (-a) s t (optimal t) 0 < 0 := by
    have e : tiltRate (-a) s t (optimal t) 0 = -a*Q t*optimal t*(2-√2) := by
      rw [tiltRate,ideal_s s k,ideal_t k]
      field_simp
      ring
    rw [e]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) qp) p) r
  have c1 : ContinuousAt (speedTwo s t (optimal t)) 0 := by unfold speedTwo; fun_prop
  have c2 : ContinuousAt (speedT t (optimal t)) 0 := by unfold speedT; fun_prop
  have c3 : ContinuousAt (tiltRate a s t (optimal t)) 0 :=
    (c1.div_const _).add (c2.const_mul _)
  have c4 : ContinuousAt (tiltRate (-a) s t (optimal t)) 0 :=
    (c1.div_const _).add (c2.const_mul _)
  have g : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioo (0:ℝ) 1 ∧ 0 < speedTwo s t (optimal t) e ∧
      speedT t (optimal t) e < 0 ∧ 0 < tiltRate a s t (optimal t) e ∧
      tiltRate (-a) s t (optimal t) e < 0 :=
    (show ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhdsGT zero_lt_one).and
      (((close_gt c1 ds).and ((close_lt c2 dt).and ((close_gt c3 h).and (close_lt c4 neg)))).filter_mono
        nhdsWithin_le_nhds)
  exact g.exists

theorem tilt_deriv {s t q e : ℝ} (a : ℝ) (hs : s ∈ Ioo (-1:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) (1/2)) (he : 0 < e) :
    HasDerivAt (fun d => tilt a (nextTwo (X 1 e) (U 1 q e) (s,t) d))
      (tiltRate a s t q e) 0 := by
  obtain ⟨d1,d2⟩ := second_derivative t q hs.2 he
  let V := nextTwo (X 1 e) (U 1 q e) (s,t)
  have z : V 0 = (s,t) := nextTwo_zero _ _ t hs.2
  have d3 : HasDerivAt artanh (1/(1-s^2)) (V 0).1 := by rw [z]; exact artanh_deriv hs
  have d4 : HasDerivAt primitive (t/Q t) (V 0).2 := by rw [z]; exact primitive_deriv ht
  convert (((d3.comp 0 d1).add (d4.comp 0 d2)).sub (d2.const_mul a)) using 1
  · rfl
  · unfold tiltRate
    ring

end Mediation.Herald
