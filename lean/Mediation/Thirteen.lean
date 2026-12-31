import Mediation.BellDynamics

/-! Conservative propagation through the complete filtered experiment.
These norm bounds also cover arbitrary extra rounds. -/

noncomputable section
namespace Mediation.Circuit
open NormedSpace
set_option maxHeartbeats 1500000

theorem initial_bound : ‖initial‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonempty _).mpr
  intro i
  fin_cases i <;> norm_num [initial]

theorem on_vector {B : Op} {c : ℝ} (hb : ‖B‖ ≤ c) (z : V) :
    ‖B z‖ ≤ c * ‖z‖ := (B.le_opNorm z).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

theorem trajectory_norm (j : ℕ) : ‖rounds (taylor A 41) j‖ ≤ 10^j := by
  induction j with
  | zero => simpa [rounds] using initial_bound
  | succ j ih =>
    have h := on_vector (polynomial_norm A_norm) (rounds (taylor A 41) j)
    rw [rounds,pow_succ]
    split
    · exact (on_vector R_norm _).trans (by linarith only [h,ih])
    · linarith only [h,ih,norm_nonneg (rounds (taylor A 41) j)]

theorem different_inputs (u v : V) :
    ‖exp A u - taylor A 41 v‖ ≤ 4 * ‖u-v‖ + 1/10^44 * ‖v‖ := by
  have he : exp A u - taylor A 41 v = exp A (u-v) + (exp A - taylor A 41) v := by
    rw [map_sub,sub_apply]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (on_vector (quarter_norm A_norm) _)
    (on_vector (quarter_error A_norm) _))

theorem accumulated_error (j : ℕ) :
    ‖rounds (exp A) j - rounds (taylor A 41) j‖ ≤ (j:ℝ) * 10^j / 10^44 := by
  induction j with
  | zero => simp [rounds]
  | succ j ih =>
    have h := different_inputs (rounds (exp A) j) (rounds (taylor A 41) j)
    have hb := trajectory_norm j
    have hu : 0 ≤ (j:ℝ) * 10^j := by positivity
    have hv : (0:ℝ) ≤ 10^j := by positivity
    rw [rounds,rounds,pow_succ,Nat.cast_succ]
    split
    · rw [← map_sub]
      exact (on_vector R_norm _).trans (by linarith only [ih,h,hb,hu,hv])
    · linarith only [ih,h,hb,hu,hv]

theorem final_error (i : Fin 6) :
    |rounds (exp A) 13 i - rounds (taylor A 41) 13 i| ≤ (1:ℝ)/10^29 := by
  have h := (norm_le_pi_norm _ i).trans (accumulated_error 13)
  rw [Real.norm_eq_abs, Pi.sub_apply] at h
  exact h.trans (by norm_num)

end Mediation.Circuit
