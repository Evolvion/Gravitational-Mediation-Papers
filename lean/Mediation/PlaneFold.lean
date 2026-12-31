import Mediation.PlaneDeterminant

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Fold the harmonic mean about half the displacement. Its
denominator is exactly 1 + R sinh², so the balanced case minimizes J. -/

open Mediation.Cell (density)
namespace Mixture
variable (m : Mixture)

def common (t : ℝ) := exp (-m.h/4)*m.f t
def den (t : ℝ) := m.a*exp (-(m.h*t))+m.b*exp (m.h*t)
def folded (t : ℝ) := (m.w (t+1/2)+m.w (-t+1/2))/2
def shape (R x : ℝ) := cosh x/(1+R*(cosh x^2-1))

theorem common_pos (t : ℝ) : 0 < m.common t := mul_pos (exp_pos _) (m.fp _)
theorem common_int : Integrable m.common volume := m.fi.const_mul _
theorem common_neg (t : ℝ) : m.common (-t) = m.common t := by
  rw [common,common,f,density,density,neg_sq]

theorem den_pos (t : ℝ) : 0 < m.den t := by
  rcases m.ha.eq_or_lt with he|hp
  · exact add_pos_of_nonneg_of_pos (mul_nonneg m.ha (exp_pos _).le) (mul_pos
      (by linarith only [m.total,he]) (exp_pos _))
  exact add_pos_of_pos_of_nonneg (mul_pos hp (exp_pos _)) (mul_nonneg m.hb (exp_pos _).le)

theorem displaced (t : ℝ) :
    m.f (t+1/2) = m.common t * exp (-(m.h*t)) ∧
    m.f (t+1/2-1) = m.common t * exp (m.h*t) := by
  unfold common f density
  constructor
  · rw [show -m.h*(t+1/2)^2 = -m.h/4+-m.h*t^2+ -(m.h*t) by ring,exp_add,exp_add]
    ring
  · rw [show -m.h*(t+1/2-1)^2 = -m.h/4+-m.h*t^2+ m.h*t by ring,exp_add,exp_add]
    ring

theorem recenter (t : ℝ) : m.w (t+1/2) = m.common t / m.den t := by
  rw [w,div_eq_div_iff (m.gp _).ne' (m.den_pos _).ne',g,left,right,
    (m.displaced t).1,(m.displaced t).2,mul_mul_mul_comm,
    ← exp_add,neg_add_cancel,exp_zero,den]
  ring

theorem den_sum (t : ℝ) : m.den t + m.den (-t) = 2*cosh (m.h*t) := by
  rw [den,den,cosh_eq,mul_neg,neg_neg]
  linear_combination (exp (m.h*t)+exp (-(m.h*t)))*m.total

theorem den_prod (t : ℝ) : m.den t * m.den (-t) = 1+m.R*(cosh (m.h*t)^2-1) := by
  rw [den,den,cosh_eq,mul_neg,neg_neg,R]
  have he : exp (m.h*t)*exp (-(m.h*t)) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  linear_combination (m.a-m.b)^2 * he + (m.a+m.b+1)*m.total

theorem folded_eq (t : ℝ) : m.folded t = m.common t * shape m.R (m.h*t) := by
  rw [folded,m.recenter,m.recenter,m.common_neg,shape,← m.den_prod,
    ← mul_div_assoc,div_add_div _ _ (m.den_pos t).ne' (m.den_pos (-t)).ne',
    mul_comm (m.den t) (m.common t),← mul_add,add_comm (m.den (-t)),m.den_sum]
  ring

theorem folded_int : Integrable m.folded volume :=
  ((m.wi.comp_add_right (1/2)).add (m.wi.comp_add_right (1/2)).comp_neg).div_const _

theorem folded_total : (∫ t, m.folded t) = m.J := by
  have hh := m.wi.comp_add_right (1/2)
  unfold folded
  rw [integral_div,integral_add hh hh.comp_neg,
    integral_neg_eq_self (fun t => m.w (t+1/2)),integral_add_right_eq_self,J]
  ring

theorem folded_mono {g : ℝ → ℝ} (hi : Integrable g volume)
    (hb : ∀ t, g t ≤ m.common t * shape m.R (m.h*t)) : (∫ t, g t) ≤ m.J := by
  rw [← m.folded_total]
  exact integral_mono hi m.folded_int (fun t => (hb t).trans_eq (m.folded_eq t).symm)

theorem shape_lower (x : ℝ) : 1/cosh x ≤ shape m.R x := by
  have hp := Real.cosh_pos x
  have hh : 0 ≤ cosh x^2-1 := by nlinarith only [Real.cosh_sq_sub_sinh_sq x,sq_nonneg (sinh x)]
  rw [shape,div_le_div_iff₀ hp (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg m.R_nn hh))]
  nlinarith only [mul_nonneg (sub_nonneg.mpr m.R_le) hh]

theorem RJ (t : ℝ) : m.R*m.w (t+1/2) ≤ m.common t := by
  have hp : m.R ≤ m.den t := by
    have he : 4*m.a*m.b ≤ m.den t^2 := by
      have hy : exp (-(m.h*t))*exp (m.h*t) = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
      unfold den
      linarith only [sq_nonneg (m.a*exp (-(m.h*t))-m.b*exp (m.h*t)),
        congrArg (fun z : ℝ => 4*m.a*m.b*z) hy]
    change m.R ≤ m.den t^2 at he
    exact le_of_sq_le_sq ((show m.R^2 ≤ m.R by nlinarith only [m.R_nn,m.R_le]).trans he)
      (m.den_pos _).le
  rw [m.recenter,← mul_div_assoc,div_le_iff₀ (m.den_pos _),mul_comm]
  exact mul_le_mul_of_nonneg_left hp (m.common_pos _).le

theorem RJ_bound : m.R*m.J ≤ exp (-m.h/4) := by
  have hh := integral_mono ((m.wi.comp_add_right (1/2)).const_mul m.R) m.common_int m.RJ
  unfold common at hh
  rw [integral_const_mul,integral_add_right_eq_self,integral_const_mul,m.ft,mul_one] at hh
  exact hh

end Mixture

end Mediation.Planes
