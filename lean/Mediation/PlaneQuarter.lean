import Mediation.PlaneLongRate

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! A dimension-free universal exclusion at u = 1/4. The argument
uses only elementary exponential constants and the continuous Gram
estimate, with no numerical subdivision. -/

open Mediation.Cell (density)
namespace Mixture
variable (m : Mixture)

theorem e131 : exp 1.31 ≤ 3.707 ∧ 1/exp 1.31 ≤ 0.27 := by
  have hh := abs_le.mp (exp_bound (x:=0.655) (by norm_num) (n:=11) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  have he : 1.925 ≤ exp 0.655 ∧ exp 0.655 ≤ 1.9252 := by
    norm_num
    constructor <;> linarith only [hh]
  rw [show (1.31:ℝ)=0.655+0.655 by norm_num,exp_add,← sq,div_le_iff₀ (by positivity)]
  constructor
  · linarith only [pow_le_pow_left₀ (exp_pos _).le he.2 2]
  · linarith only [pow_le_pow_left₀ (by norm_num) he.1 2]

theorem e262 : exp (-2.62) ≤ 0.073 := by
  rw [show (-2.62:ℝ)= -1.31+ -1.31 by norm_num,exp_add,← sq,exp_neg,← one_div]
  linarith only [pow_le_pow_left₀ (by positivity) e131.2 2]

theorem quarter_chord {h : ℝ} (hl : 5/3 ≤ h) (hr : h ≤ 2.62) :
    exp (0.5*h)+4*exp (-h) ≤ 4 := by
  let a := (2.62-h)/(2.62-5/3)
  let b := (h-5/3)/(2.62-5/3)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hr) (by norm_num)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hl) (by norm_num)
  have hs : a+b=1 := by unfold a b; ring
  have f (x y : ℝ) : exp (a*x+b*y) ≤ a*exp x+b*exp y :=
    convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hs
  have he := f (0.705*(5/3)) 1.31
  have hz := f (-(5/3)) (-2.62)
  rw [show a* -(5/3)+b* -2.62= -h by unfold a b; ring] at hz
  have hm : 0.5*h ≤ a*(0.705*(5/3))+b*1.31 := by
    unfold a b
    norm_num
    linarith only [hr]
  have hc := Twin.chord (by norm_num : (7:ℝ)/6 ≤ 5/3) le_rfl
  linarith only [(exp_le_exp.mpr hm).trans he,hz,hs,hb,mul_le_mul_of_nonneg_left hc ha,
    mul_le_mul_of_nonneg_left e131.1 hb,mul_le_mul_of_nonneg_left e262 hb]

theorem quarter_lower {u : ℝ} (hh : 2.62 ≤ m.h) (hu : 1/4 ≤ u) :
    1.265*exp (-u*m.h)^2 ≤ m.J := by
  have hp := m.hh
  have he : 1.265*√(1+1/2*m.h) ≤ exp ((2*u-1/4)*m.h) := by
    have hs : √(1+1/2*m.h) ≤ 1.52+0.165*(m.h-2.62) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by linarith only [hh],by linarith only [hh,sq_nonneg (m.h-2.62)]⟩
    have hc := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.655) 6
    norm_num [Finset.sum_range_succ,Nat.factorial] at hc
    have hk : 1.924 ≤ exp 0.655 := by norm_num; linarith only [hc]
    have hm := mul_le_mul hk (add_one_le_exp (0.25*m.h-0.655)) (by linarith only [hh])
      (exp_pos _).le
    rw [← exp_add,add_sub_cancel] at hm
    apply le_trans _ (exp_le_exp.mpr (show 0.25*m.h ≤ (2*u-1/4)*m.h by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu) hp.le]))
    linarith only [hm,hs,hh]
  apply (m.window_relative (by norm_num) he).trans
  rw [m.window_total (by norm_num),show 1+1/2*m.h = 1+m.h/2 by ring]
  exact m.J_floor

theorem quarter_upper {u : ℝ} (hh : 2.62 ≤ m.h) (hu : 1/4 ≤ u) :
    exp (-u*m.h)^2 ≤ 0.27 := by
  rw [sq,← exp_add]
  apply le_trans _ e131.2
  rw [one_div,← exp_neg,exp_le_exp]
  nlinarith only [mul_le_mul hu hh (by norm_num) (by linarith : 0 ≤ u)]

theorem quarter_D {v : ℝ} (hh : 2.62 ≤ m.h) (hv : v ≤ 0.27) (hj : 1.265*v ≤ m.J) :
    m.D^2 ≤ 0.346^2 + 1.42*(m.J-1.265*v) := by
  have he : exp (-m.h) ≤ 0.073 := (exp_le_exp.mpr (neg_le_neg hh)).trans e262
  let c := m.D-m.R*(m.J-1.265*v)
  have hc : c ≤ 0.346 := by
    have ht : m.R = 1-|m.a-m.b|^2 := by
      rw [R,sq_abs]
      linarith only [congrArg (fun z : ℝ => z^2) m.total]
    have hr : 1.265*v ≤ 0.342 := by linarith only [hv]
    unfold c D
    linarith only [mul_le_mul_of_nonneg_right he (abs_nonneg (m.a-m.b)),
      mul_le_mul_of_nonneg_left hr m.R_nn,ht,sq_nonneg (|m.a-m.b|-0.107),abs_nonneg (m.a-m.b)]
  have hd : m.D ≤ 1.073 := by
    linarith only [m.D_le,he,mul_le_mul m.R_le m.J_le m.J_nn zero_le_one]
  have hw : m.D-0.346 ≤ m.J-1.265*v := by
    unfold c at hc
    linarith only [hc,mul_le_of_le_one_left (sub_nonneg.mpr hj) m.R_le]
  have hp := mul_le_mul hw (show m.D+0.346 ≤ 1.42 by linarith only [hd])
    (show 0 ≤ m.D+0.346 by linarith only [m.D_nonneg]) (sub_nonneg.mpr hj)
  linarith only [hp]

end Mixture

end Mediation.Planes
