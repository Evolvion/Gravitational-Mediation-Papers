import Mediation.BellMatrix

noncomputable section
namespace Mediation.Bell
open Real

set_option maxHeartbeats 1800000

theorem phases (C k L δ : ℝ) (j : ℕ) (h1 : k*L*δ=π) (h2 : k*L^2=j*π) :
    kernel C k L δ 0 1 0 2 = exp (-(C*δ^2/2)) ∧
    kernel C k L δ 1 1 1 2 = -exp (-(C*δ^2/2)) ∧
    kernel C k L δ 0 0 1 1 = 0 ∧ kernel C k L δ 0 0 1 2 = 0 ∧
    kernel C k L δ 0 1 1 0 = exp (-(C*((1-k)*L^2+δ^2/8))-C*(1-k)*L*δ/2) ∧
    kernel C k L δ 0 2 1 0 = exp (-(C*((1-k)*L^2+δ^2/8))+C*(1-k)*L*δ/2) := by
  have ha : k*(0*(0:ℝ)-L*(L+δ/2)) = -(↑j*π+π/2) := by linarith
  have hb : k*(0*(0:ℝ)-L*(L-δ/2)) = -(↑j*π-π/2) := by linarith
  have hc : k*(L*(L+δ/2)-L*(L-δ/2)) = π := by linarith
  simp only [kernel, ax, byPath, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  have hlast : Matrix.vecHead (Matrix.vecTail ![L+δ/2,L-δ/2]) = L-δ/2 := rfl
  rw [hlast, ha, hb, hc, cos_neg, cos_neg, cos_add_pi_div_two, cos_sub_pi_div_two, cos_pi, sin_nat_mul_pi]
  simp [dephase]
  repeat' constructor
  all_goals ring_nf

theorem raw_formula (C k L δ a b t : ℝ) (j : ℕ)
    (h1 : k*L*δ=π) (h2 : k*L^2=j*π)
    (ha : a^2=1/6) (hb : b^2=5/6) (ht : 2*t^2=1) :
    chsh (output a b t (kernel C k L δ)) t =
    score t (exp (-(C*δ^2/2)))
      (exp (-(C*((1-k)*L^2+δ^2/8))+C*(1-k)*L*δ/2))
      (exp (-(C*((1-k)*L^2+δ^2/8))-C*(1-k)*L*δ/2)) := by
  obtain ⟨h3,h4,h5,h6,h7,h8⟩ := phases C k L δ j h1 h2
  rw [contract _ (symm C k L δ) (diag C k L δ), h3,h4,h5,h6,h7,h8]
  rw [show a^4 = (1/6)^2 by linear_combination (a^2+1/6)*ha,
      show b^4 = (5/6)^2 by linear_combination (b^2+5/6)*hb,
      ha,hb,show t^2=1/2 by linarith only [ht]]
  unfold score
  ring

/-- Single-copy, all-outcome CHSH test for the displayed commuting law. -/
theorem raw_violation (C k δ a b t : ℝ) (j : ℕ) (reg : Region C k j δ)
    (ha : a^2=1/6) (hb : b^2=5/6) (ht : 0 ≤ t) (ht2 : 2*t^2=1) :
    2.03057 < chsh (output a b t (kernel C k (j*δ) δ)) t := by
  have h1 : k*(j*δ)*δ=π := by linarith only [reg.calibration]
  have h2 : k*(↑j*δ)^2=j*π := by linear_combination (↑j:ℝ)*reg.calibration
  rw [raw_formula C k _ δ a b t j h1 h2 ha hb ht2]
  exact score_bound reg ht ht2 _

/-- Explicit positive-gap parameters, rather than a conditional contradiction. -/
theorem example_40 :
    2.03057 < chsh (output (√(1/6)) (√(5/6)) (√(1/2))
      (kernel 1 (999/1000) (40 * √(π/((999/1000)*40))) (√(π/((999/1000)*40)))))
      (√(1/2)) := by
  let δ := √(π/((999/1000)*40))
  have reg : Region 1 (999/1000) 40 δ := by
    constructor
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · unfold δ
      rw [Real.sq_sqrt (by positivity)]
      ring
  have rr : Region 1 (999/1000) (↑(40:ℕ)) δ := by simpa using reg
  have hh := raw_violation 1 (999/1000) δ (√(1/6)) (√(5/6)) (√(1/2)) 40 rr
    (Real.sq_sqrt (by norm_num)) (Real.sq_sqrt (by norm_num)) (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt (by norm_num)] ; norm_num)
  simpa only [Nat.cast_ofNat] using hh

end Mediation.Bell
