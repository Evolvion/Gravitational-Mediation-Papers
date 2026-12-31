import Mediation.PlaneSech

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Long-interaction lower bound for J on the whole half-line.
The estimate is obtained before any choice of dephasing rate. -/

open Mediation.Cell (density)
namespace Mixture
variable (m : Mixture)

open Set

def envelope (x : ℝ) := sech x-(2/m.h)*moment x

theorem env_int : IntegrableOn m.envelope (Ioi 0) :=
  sech_int.sub (moment_int.const_mul _)

theorem env_total : (∫ x in Ioi (0:ℝ), m.envelope x) = π/2-4/m.h := by
  unfold envelope
  rw [integral_sub sech_int (moment_int.const_mul _),integral_const_mul,
    sech_total,moment_total]
  ring

theorem env_point (t : ℝ) :
    m.envelope (m.h*t) ≤ exp (-m.h*t^2) * sech (m.h*t) := by
  have hp := m.hh
  have hh : 0 ≤ sech (m.h*t) := (one_div_pos.mpr (cosh_pos _)).le
  have ht := mul_le_mul_of_nonneg_right (add_one_le_exp (-m.h*t^2)) hh
  have he := mul_le_mul_of_nonneg_left (sech_upper (m.h*t)) (mul_nonneg hp.le (sq_nonneg t))
  rw [envelope,moment,show 2/m.h*((m.h*t)^2*exp (-(m.h*t))) =
    2*m.h*t^2*exp (-(m.h*t)) by field_simp]
  linarith only [ht,he]

theorem env_comparison (t : ℝ) :
    (exp (-m.h/4)*√(m.h/π))*m.envelope (m.h*t) ≤ m.folded t := by
  rw [m.folded_eq]
  apply (mul_le_mul_of_nonneg_left (m.env_point t) (show 0 ≤ exp (-m.h/4)*√(m.h/π)
    by positivity)).trans
  rw [← mul_assoc, mul_assoc (exp _) (√(m.h/π)) (exp _)]
  exact mul_le_mul_of_nonneg_left (m.shape_lower _) (m.common_pos _).le

theorem folded_abs (t : ℝ) : m.folded |t| = m.folded t := by
  rcases le_total 0 t with hh|hh
  · rw [abs_of_nonneg hh]
  rw [abs_of_nonpos hh,folded,folded,neg_neg,add_comm]

theorem J_long : exp (-m.h/4)*(π-8/m.h)/√(π*m.h) ≤ m.J := by
  have hp := m.hh
  have hi := (integrableOn_Ioi_comp_mul_left_iff m.envelope 0 hp).mpr
    (by rw [mul_zero]; exact m.env_int)
  have he := integral_mono (hi.const_mul (exp (-m.h/4)*√(m.h/π)))
    (m.folded_int.integrableOn (s:=Ioi (0:ℝ))) m.env_comparison
  rw [integral_const_mul,integral_comp_mul_left_Ioi _ _ hp,mul_zero,
    smul_eq_mul,m.env_total] at he
  have ht := integral_comp_abs (f:=m.folded)
  simp_rw [m.folded_abs] at ht
  rw [m.folded_total] at ht
  rw [ht]
  have hr : √(m.h/π)*√(π*m.h) = m.h := by
    rw [← Real.sqrt_mul (by positivity),show m.h/π*(π*m.h)=m.h^2 by
      have := pi_pos; field_simp,Real.sqrt_sq hp.le]
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
  apply le_of_eq
  rw [div_eq_iff (by positivity)]
  linear_combination -(exp (-m.h/4)*m.h⁻¹*(π-8/m.h))*hr -
    exp (-m.h/4)*(π-8/m.h)*(mul_inv_cancel₀ hp.ne')

end Mixture

end Mediation.Planes
