import Mediation.PlaneShape

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Uniform exclusion for small R = 4ab, including deterministic
inputs. The two-Gaussian comparison works for all h ≥ 5/3 at u ≥ .1475. -/

open Mediation.Cell (density)
namespace Mixture
variable (m : Mixture)

theorem window_ratio (hh : 5/3 ≤ m.h) :
    (∫ t, m.window 1 t) ≤ 0.68*(∫ t, m.window 0.1 t) := by
  rw [m.window_total (by norm_num),m.window_total (by norm_num),one_mul]
  have hp := m.hh
  have he : √(1+0.1*m.h) ≤ 0.68*√(1+m.h) := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith only [hh]⟩
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (exp_pos (-m.h/4)).le]

theorem window_relative {k r u : ℝ} (hk : 0 ≤ k)
    (he : r*√(1+k*m.h) ≤ exp ((2*u-1/4)*m.h)) :
    r * exp (-u*m.h)^2 ≤ ∫ t, m.window k t := by
  have hp := m.hh
  rw [m.window_total hk,le_div_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_right he (sq_nonneg (exp (-u*m.h)))
  rw [sq,← exp_add,← exp_add,show (2*u-1/4)*m.h+(-u*m.h+ -u*m.h) = -m.h/4 by ring,exp_add] at hh
  linarith only [hh]

theorem unequal_J {u : ℝ} (hh : 5/3 ≤ m.h) (hu : 0.1475 ≤ u) (hR : m.R ≤ 0.04) :
    1.06*exp (-u*m.h)^2 ≤ m.J := by
  have hi := m.window_int (by norm_num : (0:ℝ) ≤ 0.1)
  have hj := m.window_int zero_le_one
  have he := m.folded_mono ((hi.const_mul 1.25).sub (hj.const_mul 0.25)) (m.folded_unequal hR)
  simp only [Pi.sub_apply] at he
  rw [integral_sub (hi.const_mul _) (hj.const_mul _),integral_const_mul,
    integral_const_mul] at he
  have hl : 0.99*√(1+0.1*m.h) ≤ exp ((2*u-1/4)*m.h) := by
    have hp := m.hh
    apply le_trans _ (add_one_le_exp _)
    apply le_trans (b:=0.045*m.h+1)
    · apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      nlinarith only [sq_nonneg (m.h-2),hp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) hp.le]
  linarith only [he,m.window_ratio hh,m.window_relative (by norm_num) hl,
    sq_nonneg (exp (-u*m.h))]

theorem exp_53 {h : ℝ} (hh : 5/3 ≤ h) : exp (-h) ≤ 0.19 := by
  rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 5/3) 7
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  linarith only [he,exp_le_exp.mpr hh]

theorem unequal {u : ℝ} (hh : 5/3 ≤ m.h) (hu : 0.1475 ≤ u) (hR : m.R ≤ 0.04) :
    m.Accepts (exp (-u*m.h)) := by
  apply m.sufficient (m.unequal_J hh hu hR) (by norm_num) (e:=0.23) (f:=0.92)
  · apply m.D_le.trans
    linarith only [exp_53 hh,mul_le_mul hR m.J_le m.J_nn (by norm_num)]
  · have hh' : exp (-u*m.h)^2 ≤ 1 := by
      rw [sq,← exp_add,exp_le_one_iff]
      nlinarith only [mul_nonneg (by linarith : 0 ≤ u) m.hh.le]
    linarith only [mul_le_mul hR hh' (sq_nonneg _) (by norm_num)]
  · norm_num
  · norm_num

end Mixture

end Mediation.Planes
