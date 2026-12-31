import Mediation.KrylovPhoton

/-! Local detector response with an explicit one-photon leading term.
Only the number-zero component can contribute at leading order. -/

noncomputable section
namespace Mediation.Krylov
open Matrix Finset Mediation.Fock
open scoped Matrix
set_option maxHeartbeats 2600000

variable {n : ℕ} {δ : ℝ} {T : Op n} {A : Channel}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Idx n → E}

def remainder (n : ℕ) (δ e : ℝ) :=
  scale n e ^ (n-1) + loss n δ * leading n δ

def sharp (n : ℕ) (δ e : ℝ) :=
  leading n δ ^ 2 + total 1 * remainder n δ e ^ 2

def coarse (n k : ℕ) (δ e : ℝ) :=
  total k * (scale n e ^ (n-1) + leading n δ)^2

theorem peel (hn : 0 < n) (e : ℝ) :
    scale n e ^ (n-1) * scale n e = Real.sqrt e := by
  rw [← pow_succ,Nat.sub_add_cancel hn,scale_pow hn]

theorem residual_bound {W : ℕ → ℕ → E} (h : Hits A W) {b : ℝ} (hb : 0 ≤ b)
    (hu : ∀ j, 0 < j → ‖W 0 (j-1)‖ ≤ b ∧ ‖W 1 j‖ ≤ b) :
    response A 1 ≤ ‖W 1 0‖^2 + total 1 * b^2 := by
  rw [← (h 1).tsum_eq,(h 1).summable.tsum_eq_add_tsum_ite 0,one_initial,total,
    ← tsum_mul_right]
  apply add_le_add_right
  have he (j : ℕ) : (if j = 0 then 0 else probTerm W 1 j) ≤ majorant 1 j * b^2 := by
    split
    · exact mul_nonneg (majorant_nonneg _ _) (sq_nonneg _)
    next hj =>
      apply term_bound hb
      rw [one_amplitude,pow_one,add_mul,one_mul]
      obtain ⟨hl,hr⟩ := hu j (Nat.pos_of_ne_zero hj)
      apply (norm_sub_le _ _).trans
      rw [norm_smul,Complex.norm_natCast]
      exact add_le_add (mul_le_mul_of_nonneg_left hl (by positivity)) hr
  have hm := (majorant_summable 1).mul_right (b^2)
  exact (Summable.of_nonneg_of_le (fun j => by
    split
    · exact le_rfl
    · exact term_nonneg _ _ _) he hm).tsum_le_tsum he hm

variable (hn : 0 < n) (H : Form T δ) (hδ : smallRadius n δ)
  (h : Hits A (word D T)) (hD : ∀ i, ‖D i‖ ≤ 1)
include hn H hδ h hD

theorem coarse_bound (k : ℕ) :
    response A k ≤ coarse n k δ (vacuum A) * scale n (vacuum A)^2 := by
  have hm := weighted_bound hn H hδ (vacuum_moments h) hD
  have hd := radius H
  have he := scale_nonneg n (vacuum A)
  have hc := leading_nonneg n hd
  rw [coarse,mul_assoc,← mul_pow,add_mul,peel hn]
  apply response_bound h (by positivity)
  intro p j
  by_cases hz : 0 < p+j
  · exact ((positive_word H hδ D p j hz).trans hm).trans
      (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  rw [show p = 0 by omega,show j = 0 by omega]
  exact (unit_word h _ (by decide)).trans (le_add_of_nonneg_right (by positivity))

theorem sharp_bound :
    response A 1 ≤ sharp n δ (vacuum A) * scale n (vacuum A)^2 := by
  have hm := weighted_bound hn H hδ (vacuum_moments h) hD
  have hd := radius H
  have he := scale_nonneg n (vacuum A)
  have hc := leading_nonneg n hd
  have hl := loss_nonneg n hd
  have hi := (positive_word H hδ D 1 0 (by decide)).trans hm
  have hu (p j : ℕ) (hp : 2 ≤ p+j) :
      ‖word D T p j‖ ≤ remainder n δ (vacuum A) * scale n (vacuum A) := by
    rw [remainder,add_mul,peel hn,mul_assoc]
    exact ((long_word H hδ D p j hp).trans
      (mul_le_mul_of_nonneg_left hm hl)).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  rw [sharp,add_mul,mul_assoc (total 1),← mul_pow,← mul_pow]
  apply le_trans _ (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hi 2) _)
  apply residual_bound h (by unfold remainder; positivity)
  intro j hj
  refine ⟨?_,hu 1 j (by omega)⟩
  by_cases h' : j-1 ≤ 1
  · rw [remainder,add_mul,peel hn]
    exact (unit_word h _ h').trans (le_add_of_nonneg_right (by positivity))
  exact hu 0 _ (by omega)

theorem power_bound :
    response A 1 ^ n ≤ sharp n δ (vacuum A) ^ n * vacuum A := by
  have he := pow_le_pow_left₀ (response_nonneg A 1) (sharp_bound hn H hδ h hD) n
  rw [mul_pow,← pow_mul,Nat.mul_comm 2,pow_mul,scale_pow hn,
    Real.sq_sqrt (show 0 ≤ vacuum A from response_nonneg A 0)] at he
  exact he

end Mediation.Krylov
