import Mediation.FixedRings

/-! Numerical leading coefficients for the actual three- and four-choice
channels. The ratio theorem compares the decoded signals of two explicit
protocols on the same matched input, with every reset counted. -/

noncomputable section
namespace Mediation.RingProbe
open scoped Topology
open Filter Mediation.Choices Mediation.Field
set_option maxHeartbeats 2300000
variable {ι : Type*} {L : Filter ι} {p d : ι → ℝ} {w : ι → ℂ} {r₀ : ℝ}

def threeThree (p d : ℝ) (w : ℂ) := measured 0 0 p d 1 w d
def threeFour (p d : ℝ) (w : ℂ) := measured 0 1 p d (1+d/p) w (effective d p)
def fourFour (p d : ℝ) (w : ℂ) := measured 1 1 p d 1 w (Real.sqrt (2*d))

theorem three_three (hw : ∀ i, ‖w i‖ ≤ p i) (hd : ∀ i, 0 < d i)
    (ht : Tendsto d L (𝓝 0)) (hm : Tendsto (fun i => p i + d i) L (𝓝 0)) :
    Tendsto (fun i => threeThree (p i) (d i) (w i) / d i^2) L (𝓝 (1/2)) := by
  have hh := equal_rings (k:=0) hw hd hd ht (by simpa using hm) (by simp)
  simpa [threeThree,sq] using hh

theorem three_four (hw : ∀ i, ‖w i‖ ≤ p i) (hp : ∀ i, 0 < p i) (hd : ∀ i, 0 < d i)
    (ht : Tendsto d L (𝓝 0)) (hm : Tendsto (fun i => p i + d i) L (𝓝 0))
    (hr : Tendsto (fun i => d i / p i) L (𝓝 r₀)) :
    Tendsto (fun i => threeFour (p i) (d i) (w i) / d i^2) L (𝓝 ((2+r₀)^2/4)) := by
  have hx (i) : 0 < effective (d i) (p i) := by
    have := hd i
    have := hp i
    unfold effective
    positivity
  have hv : Tendsto (fun i => effective (d i) (p i)) L (𝓝 0) := by
    simpa only [effective_factor,zero_mul] using ht.mul (hr.const_add 2)
  have he := unequal_rings (by decide : 0 < 1) hw hp hd hr hx hv
    (by simpa using hm) (by simp)
  have hh := he.mul ((hr.const_add 2).pow 2)
  norm_num at hh
  rw [show (2+r₀)^2/4 = 1/4 * (2+r₀)^2 by ring]
  apply hh.congr'
  filter_upwards with i
  have h := hd i
  have hq : 2 + d i / p i ≠ 0 := by
    have := hp i
    positivity
  unfold threeFour
  rw [effective_factor]
  field_simp

theorem four_four (hw : ∀ i, ‖w i‖ ≤ p i) (hd : ∀ i, 0 < d i)
    (ht : Tendsto d L (𝓝 0))
    (hm : Tendsto (fun i => (p i + d i) / Real.sqrt (2*d i)) L (𝓝 0)) :
    Tendsto (fun i => fourFour (p i) (d i) (w i) / (d i*Real.sqrt (2*d i))) L
      (𝓝 (2/3)) := by
  have hx (i) : 0 < Real.sqrt (2*d i) := Real.sqrt_pos.mpr (mul_pos (by norm_num) (hd i))
  have hv : Tendsto (fun i => Real.sqrt (2*d i)) L (𝓝 0) := by
    simpa using (ht.const_mul 2).sqrt
  have hr (i) : Real.sqrt (2*d i)^(1+1) = ((1+1).factorial:ℝ) * d i := by
    rw [Real.sq_sqrt (mul_nonneg (by norm_num) (hd i).le)]
    norm_num [Nat.factorial]
  have hh := equal_rings (k:=1) hw hd hx hv (by simpa using hm) hr
  norm_num [fourFour] at hh ⊢
  exact hh

/-- Adding the fourth branch at just one site doubles the actual
leading Bell excess in the ideal-pair scaling regime. -/
theorem channel_doubling (hw : ∀ i, ‖w i‖ ≤ p i) (hp : ∀ i, 0 < p i) (hd : ∀ i, 0 < d i)
    (ht : Tendsto d L (𝓝 0)) (hm : Tendsto (fun i => p i + d i) L (𝓝 0))
    (hr : Tendsto (fun i => d i / p i) L (𝓝 0)) :
    Tendsto (fun i => threeFour (p i) (d i) (w i) / threeThree (p i) (d i) (w i)) L
      (𝓝 2) := by
  have hh := (three_four hw hp hd ht hm hr).div (three_three hw hd ht hm) (by norm_num)
  norm_num at hh
  apply hh.congr'
  filter_upwards with i
  rw [Pi.div_apply,div_div_div_cancel_right₀ (pow_ne_zero 2 (hd i).ne')]

end Mediation.RingProbe
