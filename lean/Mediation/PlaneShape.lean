import Mediation.PlaneWeights

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! A two-Gaussian minorant for strongly unequal populations. It
bypasses the integration-by-parts estimate and interval subdivision. -/

open Mediation.Cell (density)
namespace Mixture
variable (m : Mixture)

theorem cosh_minor (x : ℝ) : 1+x^2/2 ≤ cosh x := by
  have hh := (Real.hasSum_cosh x).summable.sum_le_tsum (Finset.range 2)
    (fun i _ => div_nonneg (by rw [pow_mul]; positivity) (by positivity))
  rw [← Real.cosh_eq_tsum] at hh
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  exact hh

theorem cosh_major {x : ℝ} (hx : 0 ≤ x) : cosh x ≤ exp x := by
  rw [cosh_eq]
  linarith only [exp_le_exp.mpr (by linarith : -x ≤ x)]

theorem exp_natural (n : ℕ) : exp (n:ℝ) ≤ 2.719^n := by
  rw [← mul_one (n:ℝ),exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) _

theorem exp_chop {x y : ℝ} (n : ℕ) (h : x ≤ n-y) (hy : -1 < y) :
    exp x ≤ 2.719^n/(1+y) := by
  apply (exp_le_exp.mpr h).trans
  rw [exp_sub]
  exact div_le_div₀ (by positivity) (exp_natural n) (by linarith)
    (by linarith only [add_one_le_exp y])

theorem cosh_small {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1.6) : cosh x ≤ 4 := by
  rw [cosh_eq]
  have hh := exp_chop 2 (y:=0.4) (x:=x) (by norm_num; linarith) (by norm_num)
  linarith only [hh,exp_le_one_iff.mpr (neg_nonpos.mpr hx)]

theorem cosh_middle {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 3.8) : cosh x ≤ 24 := by
  rw [cosh_eq]
  have hh := exp_chop 4 (y:=0.2) (x:=x) (by norm_num; linarith) (by norm_num)
  linarith only [hh,exp_le_one_iff.mpr (neg_nonpos.mpr hx)]

theorem exp_tail {x : ℝ} (hx : 3.8 ≤ x) :
    1.25 * exp (-0.1*x^2) * (1+0.04*exp x) ≤ 1 := by
  have h₁ : exp (-0.1*x^2) ≤ 0.26 := by
    rw [neg_mul,exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
    have hh := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.444) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at hh
    linarith only [hh,exp_le_exp.mpr (show 1.444 ≤ 0.1*x^2 by nlinarith)]
  have h₂ : exp (-0.1*x^2)*exp x ≤ 13.45 := by
    rw [← exp_add]
    linarith only [exp_chop 3 (y:=0.5) (x:= -0.1*x^2+x) (by nlinarith [sq_nonneg (x-5)])
      (by norm_num)]
  linarith only [h₁,h₂]

def minor (x : ℝ) := 1.25*exp (-0.1*x^2)-0.25*exp (-1*x^2)

theorem shape_unequal (hR : m.R ≤ 0.04) {x : ℝ} (hx : 0 ≤ x) :
    minor x ≤ shape m.R x := by
  let c := cosh x
  have hh : 1 + x^2/2 ≤ c := cosh_minor _
  have hc : 1 ≤ c := by linarith only [hh,sq_nonneg x]
  have hp : 0 ≤ c^2-1 := by nlinarith
  have hu : 1+m.R*(c^2-1) ≤ 1+0.04*(c^2-1) :=
    add_le_add_right (mul_le_mul_of_nonneg_right hR hp) _
  rw [shape]
  have hd : 0 < 1+m.R*(c^2-1) := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg m.R_nn hp)
  rw [le_div_iff₀ hd]
  rcases le_total x 1.6 with hs|hs
  · have hb : minor x ≤ (1+c)/2 := by
      unfold minor
      linarith only [exp_le_one_iff.mpr (show -0.1*x^2 ≤ 0 by nlinarith),
        add_one_le_exp (-1*x^2),hh]
    have hc' : c ≤ 4 := cosh_small hx hs
    apply (mul_le_mul hb hu hd.le (by linarith)).trans
    change _ ≤ c
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc)
      (show 0 ≤ 1-0.04*(c+1)^2 by nlinarith only [hc,hc'])]
  have hb : minor x ≤ 1.25*exp (-0.1*x^2) := sub_le_self _ (by positivity)
  rcases le_total x 3.8 with hm|hm
  · have hj : 1.25*exp (-0.1*x^2) ≤ 1 := by
      rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
      nlinarith only [add_one_le_exp (0.1*x^2),hs]
    have hc' : c ≤ 24 := cosh_middle hx hm
    apply (mul_le_mul (hb.trans hj) hu hd.le zero_le_one).trans
    change _ ≤ c
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hc')]
  have he : 1+0.04*(c^2-1) ≤ (1+0.04*exp x)*c := by
    nlinarith only [hc,mul_le_mul_of_nonneg_right (cosh_major hx) (zero_le_one.trans hc)]
  apply (mul_le_mul hb (hu.trans he) hd.le (by positivity)).trans
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (zero_le_one.trans hc) (exp_tail hm)

theorem folded_unequal (hR : m.R ≤ 0.04) (t : ℝ) :
    1.25*m.window 0.1 t - 0.25*m.window 1 t ≤ m.common t * shape m.R (m.h*t) := by
  have hh := m.shape_unequal hR (abs_nonneg (m.h*t))
  unfold minor shape at hh
  rw [sq_abs,Real.cosh_abs] at hh
  unfold window shape
  linarith only [mul_le_mul_of_nonneg_left hh (m.common_pos t).le]

end Mixture

end Mediation.Planes
