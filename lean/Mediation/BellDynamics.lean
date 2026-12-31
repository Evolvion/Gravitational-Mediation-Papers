import Mediation.ExactRounds
import Mediation.QuarterStep

/-! The two real operators of Appendix E. Their row norm bounds are proved
in coordinates. The physical unit of time here is one quarter interval. -/

noncomputable section
namespace Mediation.Circuit
set_option maxHeartbeats 2400000

def pulse : V →ₗ[ℝ] V where
  toFun z i := drive z i / 35964
  map_add' z w := by ext i; fin_cases i <;> simp [drive] <;> ring
  map_smul' c z := by ext i; fin_cases i <;> simp [drive] <;> ring

def reset : V →ₗ[ℝ] V where
  toFun z i := refund z i / 29282
  map_add' z w := by ext i; fin_cases i <;> simp [refund] <;> ring
  map_smul' c z := by ext i; fin_cases i <;> simp [refund] <;> ring

theorem coord (z : V) (i : Fin 6) : -‖z‖ ≤ z i ∧ z i ≤ ‖z‖ :=
  abs_le.mp (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z i)

theorem pulse_bound (z : V) : ‖pulse z‖ ≤ (5/4)*‖z‖ := by
  apply (pi_norm_le_iff_of_nonempty _).mpr
  intro i
  rw [Real.norm_eq_abs, abs_le]
  change -(5/4*‖z‖) ≤ drive z i / 35964 ∧ drive z i / 35964 ≤ 5/4*‖z‖
  fin_cases i <;> simp [drive] <;> constructor <;>
    linarith only [coord z 0,coord z 1,coord z 2,coord z 3,coord z 4,coord z 5,norm_nonneg z]

theorem reset_bound (z : V) : ‖reset z‖ ≤ 2*‖z‖ := by
  apply (pi_norm_le_iff_of_nonempty _).mpr
  intro i
  rw [Real.norm_eq_abs, abs_le]
  change -(2*‖z‖) ≤ refund z i / 29282 ∧ refund z i / 29282 ≤ 2*‖z‖
  fin_cases i <;> simp [refund] <;> constructor <;>
    linarith only [coord z 0,coord z 1,coord z 2,coord z 3,coord z 4,coord z 5,norm_nonneg z]

def A : Op := pulse.mkContinuous (5/4) pulse_bound
def R : Op := reset.mkContinuous 2 reset_bound

theorem A_norm : ‖A‖ ≤ 5/4 := pulse.mkContinuous_norm_le (by norm_num) pulse_bound
theorem R_norm : ‖R‖ ≤ 2 := reset.mkContinuous_norm_le (by norm_num) reset_bound

/-- Identify the integer-scaled coefficients with the differential equation
at the overlap used in the paper. -/
theorem generator (z : V) :
    let k : ℝ := 999/1000
    let h := k⁻¹ + 1
    let e := k⁻¹ - 1
    let b : ℝ := 4/9
    A z = (1/4:ℝ) • ![h*(z 2-z 0)-2*b*z 5, e*(z 3-z 1)+2*b*z 5,
      h*(z 0-z 2), e*(z 1-z 3), -z 5 - z 4/k, z 4+b*(z 0-z 1)-z 5/k] := by
  dsimp only
  ext i
  change drive z i / 35964 = _
  fin_cases i <;> norm_num [drive] <;> ring

/-- The probability missing after filtering is returned to the original
state with p=q=x=1/2. This is a linear operation on unnormalized inputs. -/
theorem reset_formula (z : V) :
    let u := (101^2*z 0 + 20^2*z 1 + 2*101*20*z 4)/121^2
    let v := (101^2*z 1 + 20^2*z 0 + 2*101*20*z 4)/121^2
    let j := ((101^2+20^2)*z 4 + 101*20*(z 0+z 1))/121^2
    let c : ℝ := 99^2/121^2
    let loss := z 0+z 1+z 2+z 3-u-v-c*(z 2+z 3)
    R z = ![u+loss/2,v+loss/2,c*z 2,c*z 3,j+loss/2,c*z 5] := by
  dsimp only
  ext i
  change refund z i / 29282 = _
  fin_cases i <;> norm_num [refund] <;> ring

def initial : V := ![1/2,1/2,0,0,1/2,0]

def rounds (B : Op) : ℕ → V
  | 0 => initial
  | j+1 => if j < 8 then R (B (rounds B j)) else B (rounds B j)

end Mediation.Circuit
