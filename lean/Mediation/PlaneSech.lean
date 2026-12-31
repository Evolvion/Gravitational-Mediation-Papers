import Mediation.PlaneUnequal

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Two half-line integrals used in the long-interaction lower
bound. The first is evaluated by an explicit primitive and the second
is the Gamma integral at three. -/

open Set Filter
namespace Mixture

def sech (x : ℝ) := 1/cosh x
def moment (x : ℝ) := x^2*exp (-x)

theorem sech_upper (x : ℝ) : sech x ≤ 2*exp (-x) := by
  rw [sech,div_le_iff₀ (cosh_pos _),cosh_eq]
  have he : exp (-x)*exp x = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  linarith only [he,sq_nonneg (exp (-x))]

theorem sech_int : IntegrableOn sech (Ioi 0) := by
  apply ((integrableOn_exp_neg_Ioi 0).const_mul 2).mono'
    (show Continuous sech from continuous_const.div Real.continuous_cosh
      (fun t => (cosh_pos t).ne')).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs,abs_of_pos (show 0<sech t from one_div_pos.mpr (cosh_pos t))]
  exact sech_upper _

theorem sech_deriv (x : ℝ) : HasDerivAt (fun t => 2*arctan (exp t)) (sech x) x := by
  convert ((Real.hasDerivAt_exp x).arctan).const_mul 2 using 1
  rw [sech,cosh_eq,exp_neg]
  have he := exp_pos x
  field_simp
  ring

theorem sech_total : (∫ x in Ioi (0:ℝ), sech x) = π/2 := by
  have hh : Tendsto (fun t => arctan (exp t)) atTop (nhds (π/2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp Real.tendsto_exp_atTop
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => sech_deriv x)
    sech_int (hh.const_mul 2),exp_zero,Real.arctan_one]
  ring

theorem moment_total : (∫ x in Ioi (0:ℝ), moment x) = 2 := by
  have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ) < 3)
    (by norm_num : (0:ℝ) < 1)
  have he := Real.Gamma_nat_eq_factorial 2
  norm_num [Nat.factorial] at he
  norm_num [he] at hh
  exact hh

theorem moment_int : IntegrableOn moment (Ioi 0) := by
  exact Integrable.of_integral_ne_zero (by rw [moment_total]; norm_num)

end Mixture

end Mediation.Planes
