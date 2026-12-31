import Mediation.PlaneFold

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Gaussian minorants of the folded reciprocal. -/

open Mediation.Cell (density)
namespace Mixture
variable (m : Mixture)

def window (k t : ℝ) := m.common t * exp (-k*(m.h*t)^2)

theorem window_eq {k : ℝ} (hk : 0 ≤ k) (t : ℝ) :
    m.window k t = exp (-m.h/4)/√(1+k*m.h) * density (m.h*(1+k*m.h)) t := by
  have hh := m.hh
  have hi : 0 < 1+k*m.h := by positivity
  unfold window common f density
  rw [show m.h*(1+k*m.h)/π = m.h/π*(1+k*m.h) by ring,Real.sqrt_mul (by positivity),
    show -(m.h*(1+k*m.h))*t^2 = -m.h*t^2 + -k*(m.h*t)^2 by ring,exp_add]
  field_simp

theorem window_int {k : ℝ} (hk : 0 ≤ k) : Integrable (m.window k) volume := by
  have hh := m.hh
  rw [show m.window k = fun t =>
    exp (-m.h/4)/√(1+k*m.h) * density (m.h*(1+k*m.h)) t from funext (m.window_eq hk)]
  exact (f_int (by positivity)).const_mul _

theorem window_total {k : ℝ} (hk : 0 ≤ k) :
    (∫ t, m.window k t) = exp (-m.h/4)/√(1+k*m.h) := by
  have hh := m.hh
  simp_rw [m.window_eq hk]
  rw [integral_const_mul,f_total (by positivity),mul_one]

theorem J_floor : exp (-m.h/4)/√(1+m.h/2) ≤ m.J := by
  rw [show 1+m.h/2=1+1/2*m.h by ring,← m.window_total (by norm_num : (0:ℝ) ≤ 1/2)]
  apply m.folded_mono (m.window_int (by norm_num))
  intro t
  rw [window]
  apply mul_le_mul_of_nonneg_left _ (m.common_pos _).le
  apply le_trans _ (m.shape_lower _)
  rw [show -(1/2:ℝ)*(m.h*t)^2 = -((m.h*t)^2/2) by ring,exp_neg,← one_div]
  exact one_div_le_one_div_of_le (cosh_pos _) (cosh_le_exp_half_sq _)

end Mixture

end Mediation.Planes
