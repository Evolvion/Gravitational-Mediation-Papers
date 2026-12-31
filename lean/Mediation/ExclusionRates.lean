import Mediation.Exclusion
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
open Real

/-! Bounds used by the short-interaction extension, the contour displacement,
and the lower estimate of the Gaussian overlap. Analytic integral identities
and the construction of the extension are in the written argument. -/
noncomputable section
namespace Mediation.Rates
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

private theorem one : 0.3678 ≤ exp (-1) ∧ exp (-1) ≤ 0.368 := by
  have H := abs_le.mp (exp_bound (x := -1) (by norm_num) (n:=11) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial] at H
  constructor <;> linarith

private theorem three : 0.472 ≤ exp (-0.75) ∧ exp (-0.75) ≤ 0.4724 := by
  have H := abs_le.mp (exp_bound (x := -0.75) (by norm_num) (n:=11) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial] at H
  constructor <;> linarith

private theorem seven : 0.416 ≤ exp (-0.875) ∧ exp (-0.875) ≤ 0.4169 := by
  have H := abs_le.mp (exp_bound (x := -0.875) (by norm_num) (n:=11) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial] at H
  constructor <;> linarith

private theorem vis : 0.449 ≤ exp (-0.8) ∧ exp (-0.8) ≤ 0.45 := by
  have H := abs_le.mp (exp_bound (x := -0.8) (by norm_num) (n:=11) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial] at H
  constructor <;> linarith

private theorem e09 : 2.459 ≤ exp (0.9) ∧ exp (0.9) ≤ 2.46 := by
  have H := abs_le.mp (exp_bound (x := 0.9) (by norm_num) (n:=11) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial] at H
  constructor <;> linarith

private theorem e06 : 1.822 ≤ exp (0.6) ∧ exp (0.6) ≤ 1.823 := by
  have H := abs_le.mp (exp_bound (x := 0.6) (by norm_num) (n:=11) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial] at H
  constructor <;> linarith

private theorem e38 : 1.4549 ≤ exp (3/8) ∧ exp (3/8) ≤ 1.4551 := by
  have H := abs_le.mp (exp_bound (x := 3/8) (by norm_num) (n:=11) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial] at H
  constructor <;> linarith

private theorem e58 : 0.5352 ≤ exp (-5/8) ∧ exp (-5/8) ≤ 0.5354 := by
  have H := abs_le.mp (exp_bound (x := -5/8) (by norm_num) (n:=11) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial] at H
  constructor <;> linarith

private theorem sqExp {x b : ℝ} (h : exp x ≤ b) : exp (x+x) ≤ b^2 := by
  rw [exp_add,← sq]
  exact pow_le_pow_left₀ (exp_pos x).le h _

theorem exp15 : exp (-(3/2)) ≤ 0.2234 := by
  have ht := sqExp three.2
  rw [show -(3/2:ℝ)= -0.75 + -0.75 by norm_num]
  linarith only [ht]

theorem exp2 : exp (-2) ≤ 0.136 := by
  have ht := sqExp one.2
  rw [show (-2:ℝ)= -1 + -1 by norm_num]
  linarith only [ht]

theorem exp35 : exp (-(7/2)) ≤ 0.03024 := by
  have ht := sqExp (sqExp seven.2)
  rw [show -(7/2:ℝ)=(-0.875 + -0.875)+(-0.875 + -0.875) by norm_num]
  linarith only [ht]

private theorem twice {x a : ℝ} (ha : 0 ≤ a) (h : a ≤ cos x) : 2*a^2-1 ≤ cos (2*x) := by
  rw [cos_two_mul]
  linarith only [pow_le_pow_left₀ ha h 2]

theorem cos1 : 0.54 < cos 1 := by
  have h := twice (by norm_num) (one_sub_sq_div_two_le_cos (x:=1/16))
  have k := twice (by norm_num) h
  have m := twice (by norm_num) k
  have j := twice (by norm_num) m
  rw [show (2:ℝ)*(2*(2*(2*(1/16))))=1 by norm_num] at j
  linarith only [j]

theorem contour {h C : ℝ} (hh : 2 ≤ h) (hc : 1 ≤ C) :
    exp (-2*C+1/h)/cos 1 < 0.414 ∧ exp (-4*C+1/h)/cos 1 < 0.056 := by
  have hd : 1/h ≤ 1/2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  constructor
  · rw [div_lt_iff₀ cos_one_pos]
    linarith only [cos1,exp15,exp_le_exp.mpr (show -2*C+1/h ≤ -(3/2) by linarith)]
  · rw [div_lt_iff₀ cos_one_pos]
    linarith only [cos1,exp35,exp_le_exp.mpr (show -4*C+1/h ≤ -(7/2) by linarith)]

theorem short {u h : ℝ} (hu : 1/5 ≤ u) (hh : 0 ≤ h) (hs : h ≤ 3/2) :
    exp (-(u*h)) ≤ 1/cosh (h/2) := by
  rw [exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (cosh_pos _)
  apply (cosh_le_exp_half_sq _).trans
  exact exp_le_exp.mpr (by nlinarith)

theorem chord {h : ℝ} (hl : 3/2 ≤ h) (hr : h ≤ 2) :
    exp (3*h/5)+4*exp (-h) ≤ 4 := by
  let a := 4-2*h
  let b := 2*h-3
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : 0 ≤ b := by unfold b; linarith
  have hs : a+b=1 := by unfold a b; ring
  have f (x y : ℝ) : exp (a*x+b*y) ≤ a*exp x+b*exp y :=
    convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hs
  have he := f 0.9 (0.6+0.6)
  have hn := f (-(3/2)) (-2)
  rw [show a*0.9+b*(0.6+0.6)=3*h/5 by unfold a b; ring] at he
  rw [show a* -(3/2)+b* -2= -h by unfold a b; ring] at hn
  linarith only [he,hn,hs,ha,hb,mul_le_mul_of_nonneg_left e09.2 ha,
    mul_le_mul_of_nonneg_left (sqExp e06.2) hb,
    mul_le_mul_of_nonneg_left exp15 ha,mul_le_mul_of_nonneg_left exp2 hb]

theorem medium {u h : ℝ} (hu : 1/5 ≤ u) (hl : 3/2 ≤ h) (hr : h ≤ 2) :
    exp (-h) ≤ 1/3 ∧ (exp (-(u*h)))^2 ≤ 4*exp (-h)*(1-exp (-h)) := by
  constructor
  · linarith only [exp15,exp_le_exp.mpr (show -h ≤ -(3/2) by linarith)]
  · have hh := mul_le_mul_of_nonneg_left (chord hl hr) (exp_pos (-h)).le
    rw [sq,← exp_add]
    apply le_trans (b:=exp (-h + 3*h/5))
    · exact exp_le_exp.mpr (by nlinarith)
    rw [exp_add]
    linarith

theorem vis_bound {u h : ℝ} (hu : 1/5 ≤ u) (hh : 2 ≤ h) :
    0 < exp (-(2*u*h)) ∧ exp (-(2*u*h)) ≤ 0.45 := by
  exact ⟨exp_pos _,(exp_le_exp.mpr (by nlinarith : -(2*u*h) ≤ -0.8)).trans vis.2⟩

theorem tilt {m T : ℝ} (hm : 1 ≤ m)
    (hc : m^2*(1-2*T)*(1-T) ≤ T) : 1/4 ≤ T := by
  by_contra! h
  have hh := mul_nonneg (show 0 ≤ m^2-1 by nlinarith)
    (mul_nonneg (show 0 ≤ 1-2*T by linarith) (show 0 ≤ 1-T by linarith))
  linarith only [hh,hc,h,sq_nonneg T]

theorem tangent {h : ℝ} (hh : 2 ≤ h) :
    1.05*√(1+h/2) ≤ exp (3*h/20)+exp (-h/4)/4 := by
  have h1 (x y : ℝ) : exp y*(1+(x-y)) ≤ exp x := by
    have H := mul_le_mul_of_nonneg_left (add_one_le_exp (x-y)) (exp_pos y).le
    rw [← exp_add,add_sub_cancel] at H
    linarith
  have h2 := h1 (3*h/20) (3/8)
  have h3 := h1 (-h/4) (-5/8)
  have h4 : √(1+h/2) ≤ 3/2+(h-5/2)/6 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith, by linarith only [sq_nonneg (h-5/2)]⟩
  have h5 : 0.184 ≤ (3/20)*exp (3/8)-(1/16)*exp (-5/8) := by
    linarith only [e38.1,e58.2]
  linarith only [h2,h3,h4,e38.1,e58.1,
      mul_le_mul_of_nonneg_right h5 (show 0 ≤ h-2 by linarith),hh]

/-- Supply the lower estimate after Jensen and the Gaussian integration. -/
theorem overlap {h u x J : ℝ} (hu : 1/5 ≤ u) (hh : 2 ≤ h)
    (hj : exp (-h/4) ≤ J*√(1+h/2)*(1-x^2/4)) (hx : x^2 ≤ 1) :
    1.05+0.26*x^2 ≤ J/exp (-(2*u*h))+J/4 := by
  have hs : 0 < √(1+h/2) := by positivity
  have hm := mul_le_mul_of_nonneg_left hj (exp_pos (2*u*h)).le
  rw [← exp_add] at hm
  have he := exp_le_exp.mpr (show 3*h/20 ≤ 2*u*h+ -h/4 by nlinarith)
  rw [exp_neg,div_inv_eq_mul]
  apply le_of_mul_le_mul_right _ (mul_pos hs (show 0 < 1-x^2/4 by linarith))
  have hc : (1.05+0.26*x^2)*(1-x^2/4) ≤ 1.05 := by
    linarith only [sq_nonneg x,sq_nonneg (x^2)]
  linarith only [mul_le_mul_of_nonneg_right hc hs.le,tangent hh,hj,he,hm]

end Mediation.Rates
