import Mediation.BandPower

/-! Twenty decimals of π suffice even at the largest grid size. A
bound per lattice point avoids assuming any normalization of a rounded
Gaussian. -/

noncomputable section
namespace Mediation.Band
open Mediation.Cell Mediation.Planes
open Real

variable {d : ℚ}

theorem πhi_bounds : π ≤ (πhi:ℝ) ∧ (πhi:ℝ) ≤ (1+1/10^20)^2*π := by
  norm_num [πhi]
  constructor <;> linarith only [pi_lt_d20,pi_gt_d20]

theorem height_squares (hd : 0 ≤ d) :
    (height d:ℝ)^2 ≤ (d:ℝ)/πhi * P^2 ∧
      (d:ℝ)/πhi * P^2 < ((height d:ℝ)+1)^2 := by
  let t := d/πhi*P^2
  have ht : 0 ≤ t := by unfold t πhi; positivity
  have hc : (t:ℝ) = (d:ℝ)/πhi * P^2 := by unfold t;push_cast;rfl
  rw [← hc]
  have hl := Nat.sqrt_le' ⌊t⌋₊
  have hr := Nat.lt_succ_sqrt' ⌊t⌋₊
  obtain ⟨hl',hr'⟩ := cast_floor ht
  exact ⟨le_trans (by exact_mod_cast hl : ((Nat.sqrt ⌊t⌋₊:ℕ):ℝ)^2 ≤ (⌊t⌋₊:ℝ)) hl',
    lt_of_lt_of_le hr' (by exact_mod_cast Nat.succ_le_of_lt hr :
      (⌊t⌋₊:ℝ)+1 ≤ (((Nat.sqrt ⌊t⌋₊:ℕ):ℝ)+1)^2)⟩

theorem height_bounds (hd : 0 ≤ d) (hu : d ≤ 1) :
    fraction (height d) ≤ √((d:ℝ)/π) ∧
      √((d:ℝ)/π) ≤ fraction (height d) + 1/10^19 := by
  have hd' : (0:ℝ) ≤ d := by exact_mod_cast hd
  have hu' : (d:ℝ) ≤ 1 := by exact_mod_cast hu
  obtain ⟨hl,hr⟩ := πhi_bounds
  have hp := pi_pos.trans_le hl
  obtain ⟨a,b⟩ := height_squares hd
  have hh : √((d:ℝ)/πhi) ≤ 1 := sqrt_le_one.mpr
    ((div_le_one hp).mpr (by linarith only [hl,hu',pi_gt_three]))
  have h₀ : √((d:ℝ)/πhi) ≤ fraction (height d) + 1/P := by
    rw [fraction,← add_div,sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [div_pow,le_div_iff₀ (pow_pos Ppos _)]
    exact b.le
  have h₁ : √((d:ℝ)/π) ≤ (1+1/10^20)*√((d:ℝ)/πhi) := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt (div_nonneg hd' hp.le),← mul_div_assoc,div_le_div_iff₀ pi_pos hp]
    exact (mul_le_mul_of_nonneg_left hr hd').trans_eq (by ring)
  refine ⟨?_,?_⟩
  · rw [fraction,le_sqrt (by positivity) (div_nonneg hd' pi_pos.le),div_pow,div_le_iff₀ (pow_pos Ppos _)]
    exact a.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hd' pi_pos hl)
      (sq_nonneg _))
  norm_num [P] at h₀
  linarith only [hh,h₀,h₁]

end Mediation.Band
