import Mediation.PlaneMixture

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Gaussian cancellation of the stationary nearest-neighbor
overlap. The displaced correction is paid only once, after combining
both spin axes. -/

variable {β : Type} [Fintype β]
open Mediation.Cell (density)

namespace Orbit
variable (o : Orbit β) (m : Mixture)

def γ := ip (o.v 1) (o.v 0)
def gram (w : ℂ) (t : ℝ) := (o.phase w t * o.γ).re
def interference (w : ℂ) (t : ℝ) :=
  m.left t * o.gram w t - m.right t * o.gram w (t-1) +
  2*m.a*m.b*(m.w t * (o.gram w (t-1)-o.gram w t))

theorem γ_bound : ‖o.γ‖ ≤ 1 := ip_bound (o.unit _) (o.unit _)

theorem γ_shift (t : ℝ) : ip (o.v (t+1)) (o.v t) = o.γ := by
  simpa only [zero_add,add_comm 1 t,γ] using o.shift 1 0 t

theorem gram_cont (w : ℂ) : Continuous (o.gram w) := by
  unfold gram phase rot
  fun_prop

theorem gram_bound (w : ℂ) (t : ℝ) : |o.gram w t| ≤ ‖w‖ := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,o.phase_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) o.γ_bound

theorem gram_f_int (w : ℂ) : Integrable (fun t => m.f t * o.gram w t) volume :=
  times_bound m.fi (o.gram_cont w) (o.gram_bound w)

theorem gram_f (w : ℂ) (hw : 2*m.h ≤ o.ω) :
    |∫ t, m.f t * o.gram w t| ≤ exp (-m.h)*‖w‖ := by
  have he (t : ℝ) : m.f t * o.gram w t =
      RCLike.re ((density m.h t:ℂ) * (w*o.γ * rot (-o.ω) t)) := by
    change density m.h t * (w*rot (-o.ω) t * o.γ).re = Complex.re _
    rw [Complex.re_ofReal_mul,mul_right_comm]
  simp_rw [he]
  rw [integral_re (f_char_int m.hh _ _),f_char m.hh]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_mul,mul_comm (exp _)]
  exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) o.γ_bound)
    (f_char_norm m.hh hw) (norm_nonneg _) (norm_nonneg _)

theorem gram_d (w : ℂ) (t : ℝ) : |o.gram w (t-1)-o.gram w t| ≤ 2*‖w‖ :=
  (abs_sub _ _).trans ((add_le_add (o.gram_bound _ _) (o.gram_bound _ _)).trans_eq (two_mul _).symm)

theorem gram_w_int (w : ℂ) :
    Integrable (fun t => m.w t * (o.gram w (t-1)-o.gram w t)) volume :=
  times_bound m.wi (((o.gram_cont w).comp (continuous_id'.sub continuous_const)).sub
    (o.gram_cont w)) (o.gram_d w)

theorem gram_w (w : ℂ) : |∫ t, m.w t * (o.gram w (t-1)-o.gram w t)| ≤ m.J * (2*‖w‖) := by
  rw [Mixture.J,← integral_mul_const]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (o.gram_w_int m w).abs (m.wi.mul_const _)
  intro t
  dsimp only
  rw [abs_mul,abs_of_pos (m.wp _)]
  exact mul_le_mul_of_nonneg_left (o.gram_d _ _) (m.wp _).le

theorem interference_int (w : ℂ) : Integrable (o.interference m w) volume := by
  have hf := o.gram_f_int m w
  unfold interference Mixture.left Mixture.right
  simp_rw [mul_assoc m.a,mul_assoc m.b]
  exact ((hf.const_mul _).sub ((hf.comp_sub_right 1).const_mul _)).add
    ((o.gram_w_int m w).const_mul _)

theorem interference_bound (w : ℂ) (hw : 2*m.h ≤ o.ω) :
    |∫ t, o.interference m w t| ≤ (exp (-m.h)*|m.a-m.b|+m.R*m.J)*‖w‖ := by
  have hf := o.gram_f_int m w
  unfold interference Mixture.left Mixture.right
  simp_rw [mul_assoc m.a,mul_assoc m.b]
  have hi : Integrable (fun t => m.a*(m.f t * o.gram w t)-m.b*(m.f (t-1) * o.gram w (t-1))) volume :=
    (hf.const_mul _).sub ((hf.comp_sub_right 1).const_mul _)
  rw [integral_add hi
       ((o.gram_w_int m w).const_mul _),
    integral_sub (hf.const_mul _) ((hf.comp_sub_right 1).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,
    integral_sub_right_eq_self (fun t => m.f t * o.gram w t),← sub_mul]
  apply (abs_add_le _ _).trans
  have hp := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) m.ha) m.hb
  rw [abs_mul,abs_mul,abs_of_nonneg hp]
  apply (add_le_add (mul_le_mul_of_nonneg_left (o.gram_f m w hw) (abs_nonneg (m.a-m.b)))
    (mul_le_mul_of_nonneg_left (o.gram_w m w) hp)).trans_eq
  unfold Mixture.R
  ring

theorem gram_linear (x y : ℂ) (a b t : ℝ) :
    o.gram (a*x+b*y) t = a*o.gram x t + b*o.gram y t := by
  simp only [gram,phase,add_mul,mul_assoc,Complex.add_re,Complex.re_ofReal_mul]

theorem interference_linear (x y : ℂ) (a b t : ℝ) :
    o.interference m (a*x+b*y) t =
      a*o.interference m x t + b*o.interference m y t := by
  simp only [interference,o.gram_linear]
  ring

end Orbit

end Mediation.Planes
