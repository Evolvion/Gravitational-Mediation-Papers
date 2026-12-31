import Mediation.OffsetPrimitive

/-! Transform identity for the common-offset cubic. The fourth finite
difference of the exponential appears without any division by the phase,
so all exact alias frequencies are included. -/

noncomputable section
namespace Mediation.Planes.Offset
open MeasureTheory Set Mediation.Cell
set_option maxHeartbeats 3200000

def transform (z : ℂ) := ∫ x : ℝ, (cubic x : ℂ) * Complex.exp (z*x)

theorem split_transform (z : ℂ) :
    6 * transform z =
      (∫ x in (-2:ℝ)..2, bump (-2) z x) - 4 * (∫ x in (-2:ℝ)..2, bump (-1) z x) +
        6 * (∫ x in (-2:ℝ)..2, bump 0 z x) - 4 * (∫ x in (-2:ℝ)..2, bump 1 z x) := by
  have hh : transform z = ∫ x in (-2:ℝ)..2, (cubic x:ℂ) * Complex.exp (z*x) := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [cubic_support hx,Complex.ofReal_zero,zero_mul])).symm
  have hi (a) := bump_int a z (-2) 2
  rw [hh,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hi (-2)) ((hi (-1)).const_mul 4),
    ← intervalIntegral.integral_add ((hi (-2)).sub ((hi (-1)).const_mul 4))
      ((hi 0).const_mul 6),
    ← intervalIntegral.integral_sub (((hi (-2)).sub ((hi (-1)).const_mul 4)).add
      ((hi 0).const_mul 6)) ((hi 1).const_mul 4)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by norm_num : (-2:ℝ) ≤ 2)]
  intro x hx
  dsimp only
  rw [← mul_assoc,ramp_cubic hx]
  unfold bump
  ring

theorem transform_eq (z : ℂ) :
    z^4 * transform z * Complex.exp z ^ 2 = (1-Complex.exp z)^4 := by
  have hh := congrArg (fun x => z^4 * x) (split_transform z)
  rw [mul_sub,mul_add,mul_sub,mul_left_comm (z^4) 4,mul_left_comm (z^4) 6,mul_left_comm (z^4) 6,
    mul_left_comm (z^4) 4,bump_transform _ _ (by norm_num) (by norm_num),
    bump_transform _ _ (by norm_num) (by norm_num),
    bump_transform _ _ (by norm_num) (by norm_num),
    bump_transform _ _ (by norm_num) (by norm_num)] at hh
  unfold primitive at hh
  push_cast at hh
  have e₂ : Complex.exp (z*2) = Complex.exp z ^ 2 := by rw [mul_two,Complex.exp_add,sq]
  have e₁ : Complex.exp (z*(-1)) * Complex.exp z = 1 := by
    rw [← Complex.exp_add,show z*(-1)+z=0 by ring,Complex.exp_zero]
  have e₀ : Complex.exp (z*(-2)) * Complex.exp z ^ 2 = 1 := by
    rw [← e₂,← Complex.exp_add,show z*(-2)+z*2=0 by ring,Complex.exp_zero]
  rw [e₂,mul_zero,Complex.exp_zero,mul_one z] at hh
  linear_combination Complex.exp z ^ 2 / 6 * hh + e₀ - 4 * Complex.exp z * e₁

end Mediation.Planes.Offset
