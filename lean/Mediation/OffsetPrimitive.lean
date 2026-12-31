import Mediation.PlaneCheck

/-! Paper II. Exact transform of the common cardinal spline. First
compute a primitive on the positive side of a truncated cubic. -/

noncomputable section
namespace Mediation.Planes.Offset
open MeasureTheory Set intervalIntegral Mediation.Cell
set_option maxHeartbeats 2600000

def ramp (a x : ℝ) : ℂ := ((max 0 (x-a) : ℝ):ℂ)^3

def bump (a : ℝ) (z : ℂ) (x : ℝ) := ramp a x * Complex.exp (z*x)

def primitive (a : ℝ) (z : ℂ) (x : ℝ) :=
  (z^3*((x:ℂ)-a)^3 - 3*z^2*((x:ℂ)-a)^2 + 6*z*((x:ℂ)-a) - 6) * Complex.exp (z*x)

theorem primitive_deriv (a : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (primitive a z) (z^4 * (((x:ℂ)-a)^3 * Complex.exp (z*x))) x := by
  have hx : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  have h := hx.sub_const (a:ℂ)
  have he := (hx.const_mul z).cexp
  have hh := (((((h.pow 3).const_mul (z^3)).sub ((h.pow 2).const_mul (3*z^2))).add
    (h.const_mul (6*z))).sub_const 6).mul he
  convert hh using 1
  · rfl
  norm_num [Pi.pow_apply,Pi.add_apply,Pi.sub_apply]
  ring

theorem bump_int (a : ℝ) (z : ℂ) (l r : ℝ) : IntervalIntegrable (bump a z) volume l r :=
  (show Continuous (bump a z) by unfold bump ramp; fun_prop).intervalIntegrable _ _

theorem bump_transform (a : ℝ) (z : ℂ) (hl : -2 ≤ a) (hr : a ≤ 2) :
    z^4 * (∫ x in (-2:ℝ)..2, bump a z x) =
      primitive a z 2 + 6*Complex.exp (z*a) := by
  have hz : (∫ x in (-2:ℝ)..a, bump a z x) = 0 := by
    have hh : (∫ x in (-2:ℝ)..a, bump a z x) = ∫ _ in (-2:ℝ)..a, (0:ℂ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hl]
      intro x hx
      simp [bump,ramp,max_eq_left (sub_nonpos.mpr hx.2)]
    rw [hh]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (bump_int a z (-2) a)
    (bump_int a z a 2),hz,zero_add,← intervalIntegral.integral_const_mul]
  have hh : (∫ x in a..2, z^4 * bump a z x) = primitive a z 2 - primitive a z a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ ((bump_int a z a 2).const_mul _)
    rw [uIcc_of_le hr]
    intro x hx
    rw [bump,ramp,max_eq_right (sub_nonneg.mpr hx.1),Complex.ofReal_sub]
    exact primitive_deriv a z x
  rw [hh,show primitive a z a = -6 * Complex.exp (z*a) by simp [primitive]]
  ring

theorem ramp_cubic {x : ℝ} (h : x ∈ Icc (-2:ℝ) 2) :
    6 * (cubic x:ℂ) = ramp (-2) x - 4 * ramp (-1) x + 6 * ramp 0 x - 4 * ramp 1 x := by
  unfold ramp
  rcases le_total x (-1) with hx|hx
  · rw [show x = x+2-2 by ring]
    rw [cubic_right (show x+2 ∈ Icc (0:ℝ) 1 by constructor <;> linarith [h.1]),
      max_eq_right (by linarith [h.1]),max_eq_left (by linarith),max_eq_left (by linarith),
      max_eq_left (by linarith)]
    push_cast
    ring
  rcases le_total x 0 with hz|hz
  · rw [show x = x+1-1 by ring]
    rw [cubic_second (show x+1 ∈ Icc (0:ℝ) 1 by constructor <;> linarith),
      max_eq_right (by linarith),max_eq_right (by linarith),max_eq_left (by linarith),
      max_eq_left (by linarith)]
    push_cast
    ring
  rcases le_total x 1 with hu|hu
  · rw [cubic_first (show x ∈ Icc (0:ℝ) 1 from ⟨hz,hu⟩),
      max_eq_right (by linarith),max_eq_right (by linarith),max_eq_right (by linarith),
      max_eq_left (by linarith)]
    push_cast
    ring
  rw [show x = x-1+1 by ring]
  rw [cubic_left (show x-1 ∈ Icc (0:ℝ) 1 by constructor <;> linarith [h.2]),
    max_eq_right (by linarith),max_eq_right (by linarith),max_eq_right (by linarith),
    max_eq_right (by linarith)]
  push_cast
  ring

end Mediation.Planes.Offset
