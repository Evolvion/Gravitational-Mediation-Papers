import Mediation.PlaneBridge

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Harmonic overlap for the two displaced Gaussian profiles.
Allow either population to vanish. -/

open Mediation.Cell (density)

structure Mixture where
  h : ℝ
  a : ℝ
  b : ℝ
  hh : 0 < h
  ha : 0 ≤ a
  hb : 0 ≤ b
  total : a+b = 1

namespace Mixture
variable (m : Mixture)

def f := density m.h
def left (t : ℝ) := m.a * m.f t
def right (t : ℝ) := m.b * m.f (t-1)
def g (t : ℝ) := m.left t + m.right t
def z (t : ℝ) := m.left t - m.right t
def w (t : ℝ) := m.f t * m.f (t-1) / m.g t
def J := ∫ t : ℝ, m.w t
def R := 4*m.a*m.b
def cross (t : ℝ) := 2*m.a*m.b*m.w t

theorem R_nn : 0 ≤ m.R := mul_nonneg (mul_nonneg (by norm_num) m.ha) m.hb
theorem R_le : m.R ≤ 1 := by
  unfold R
  nlinarith only [sq_nonneg (m.a-m.b),congrArg (fun x : ℝ => x^2) m.total]
theorem diff_le : |m.a-m.b| ≤ 1 := by
  exact abs_le.mpr ⟨by linarith only [m.ha,m.total],by linarith only [m.hb,m.total]⟩

theorem fp (t : ℝ) : 0 < m.f t := f_pos m.hh _
theorem fi : Integrable m.f volume := f_int m.hh
theorem ft : (∫ t, m.f t) = 1 := f_total m.hh
theorem lp (t : ℝ) : 0 ≤ m.left t := mul_nonneg m.ha (m.fp _).le
theorem rp (t : ℝ) : 0 ≤ m.right t := mul_nonneg m.hb (m.fp _).le

theorem gp (t : ℝ) : 0 < m.g t := by
  rcases m.ha.eq_or_lt with he|hp
  · exact add_pos_of_nonneg_of_pos (m.lp _) (mul_pos (by linarith only [he,m.total]) (m.fp _))
  exact add_pos_of_pos_of_nonneg (mul_pos hp (m.fp _)) (m.rp _)

theorem gi : Integrable m.g volume :=
  (m.fi.const_mul _).add ((m.fi.comp_sub_right 1).const_mul _)

theorem gt : (∫ t, m.g t) = 1 := by
  unfold g left right
  rw [integral_add (m.fi.const_mul _) ((m.fi.comp_sub_right 1).const_mul _),
    integral_const_mul,integral_const_mul,integral_sub_right_eq_self,m.ft,mul_one,mul_one,m.total]

theorem wp (t : ℝ) : 0 < m.w t := div_pos (mul_pos (m.fp _) (m.fp _)) (m.gp _)

theorem wc : Continuous m.w := by
  have hc : Continuous m.f := f_cont _
  exact (hc.mul (hc.comp (continuous_id'.sub continuous_const))).div
    (by unfold g left right; fun_prop) (fun t => (m.gp t).ne')

theorem w_le (t : ℝ) : m.w t ≤ m.a*m.f (t-1) + m.b*m.f t := by
  rw [w,div_le_iff₀ (m.gp _),g,left,right]
  have hh := mul_nonneg (mul_nonneg m.ha m.hb) (sq_nonneg (m.f t-m.f (t-1)))
  linear_combination hh - (m.a+m.b+1)*m.f t*m.f (t-1)*m.total

theorem wi : Integrable m.w volume := by
  apply (((m.fi.comp_sub_right 1).const_mul m.a).add (m.fi.const_mul m.b)).mono'
    m.wc.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs,abs_of_pos (m.wp _)]
  exact m.w_le _

theorem J_nn : 0 ≤ m.J := integral_nonneg (fun t => (m.wp t).le)

theorem J_le : m.J ≤ 1 := by
  apply (integral_mono m.wi (((m.fi.comp_sub_right 1).const_mul m.a).add
    (m.fi.const_mul m.b)) m.w_le).trans_eq
  simp only [Pi.add_apply]
  rw [integral_add ((m.fi.comp_sub_right 1).const_mul _) (m.fi.const_mul _),
    integral_const_mul,integral_const_mul,integral_sub_right_eq_self,m.ft,mul_one,mul_one,m.total]

theorem cross_id (t : ℝ) : m.cross t * m.g t = 2*m.left t*m.right t := by
  rw [cross,w,mul_assoc,div_mul_cancel₀ _ (m.gp _).ne',left,right]
  ring

theorem z_sq (t : ℝ) : m.z t ^ 2 = (m.g t-m.R*m.w t)*m.g t := by
  have hh := m.cross_id t
  unfold cross g at hh
  unfold z g R
  linear_combination 2*hh

end Mixture

end Mediation.Planes
