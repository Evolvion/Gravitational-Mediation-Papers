import Mediation.OffsetTaylor

/-! Rounding the two coordinates of the polynomial phase costs at most
two integer units. Together with the analytic error this gives a
uniform, scaled phase error of at most four units. -/

noncomputable section
namespace Mediation.Planes.Offset
set_option maxHeartbeats 2600000

def coord (z : ℤ × ℤ) := (z.1:ℂ)+(z.2:ℂ)*Complex.I

theorem floor_error (r : ℚ) : ‖(⌊r⌋:ℂ)-(r:ℂ)‖ ≤ 1 := by
  have he : |(⌊r⌋:ℚ)-r| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Int.floor_le _))]
    linarith [Int.lt_floor_add_one r]
  rw [show (⌊r⌋:ℂ)-(r:ℂ) = (((⌊r⌋:ℚ)-r:ℚ):ℂ) by push_cast; rfl,Complex.norm_ratCast]
  exact_mod_cast he

theorem coord_error (z : ℤ × ℤ) (a b : ℂ)
    (ha : ‖(z.1:ℂ)-a‖ ≤ 1) (hb : ‖(z.2:ℂ)-b‖ ≤ 1) :
    ‖coord z - (a+b*Complex.I)‖ ≤ 2 := by
  rw [coord,add_sub_add_comm,← sub_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one]
  linarith only [ha,hb]

theorem phase_floor (Q : ℕ) (y : ℚ) :
    ‖coord (phase Q y) - (Q:ℂ)*fromRat (taylor y 40).re (taylor y 40).im‖ ≤ 2 := by
  rw [fromRat,mul_add,← mul_assoc]
  apply coord_error
  · have hh := floor_error ((taylor y 40).re * Q)
    rw [Rat.cast_mul,Rat.cast_natCast,mul_comm _ (Q:ℂ)] at hh
    exact hh
  · have hh := floor_error ((taylor y 40).im * Q)
    rw [Rat.cast_mul,Rat.cast_natCast,mul_comm _ (Q:ℂ)] at hh
    exact hh

variable {Q : ℕ} {y : ℚ}

theorem phase_units (hQ : Q ≤ 10^24) (hl : 0 ≤ y) (hu : y ≤ 2) :
    ‖coord (phase Q y) - (Q:ℂ)*unit y‖ ≤ 4 := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((Q:ℂ)*fromRat (taylor y 40).re
    (taylor y 40).im) _).trans
  rw [← mul_sub,norm_mul,Complex.norm_natCast]
  have h : (Q:ℝ) ≤ 10^24 := by exact_mod_cast hQ
  linarith only [phase_floor Q y,mul_le_mul h (taylor_error hl hu) (norm_nonneg _) (by positivity)]

theorem phase_error (hQ : Q ≤ 10^24) (hp : 0 < Q) (hl : 0 ≤ y) (hu : y ≤ 2) :
    ‖coord (phase Q y) / Q - unit y‖ ≤ 4/(Q:ℝ) := by
  rw [div_sub' (by exact_mod_cast hp.ne' : (Q:ℂ) ≠ 0),norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (phase_units hQ hl hu) (by positivity)

theorem phase_norm (hQ : Q ≤ 10^24) (hp : 0 < Q) (hl : 0 ≤ y) (hu : y ≤ 2) :
    ‖coord (phase Q y) / Q‖ ≤ 1+4/(Q:ℝ) := by
  apply (norm_le_norm_sub_add _ (unit y)).trans
  rw [unit_norm,add_comm]
  exact add_le_add_right (phase_error hQ hp hl hu) 1

end Mediation.Planes.Offset
