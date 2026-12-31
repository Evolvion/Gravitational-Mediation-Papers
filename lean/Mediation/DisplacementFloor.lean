import Mediation.DisplacementMirror

/-! A lower estimate for conjugate experiments. It only needs the
vacuum cost, the low-occupation transfer entry, and the one-photon
response of the first decoder. -/

noncomputable section
namespace Mediation.Displacement
open Finset Mediation.Fock
open scoped ComplexConjugate
set_option maxHeartbeats 2600000

variable {A B : Channel} {q : ℝ}

theorem negative_tail (A B : Channel) (hq : 0 ≤ q) (hu : q ≤ 1/4) (m : ℕ) :
    -(2*(2*q)^m) ≤ ∑' n, weighted A B q (n+m) := by
  have hn : 0 ≤ 2*q := by positivity
  have hl : 2*q < 1 := by linarith
  have hp := (summable_geometric_of_lt_one hn hl).mul_right ((2*q)^m)
  have he (n : ℕ) : ‖weighted A B q (n+m)‖ ≤ (2*q)^n * (2*q)^m := by
    rw [← pow_add]
    exact weighted_bound A B hq _
  have hs := Summable.of_norm_bounded hp he
  rw [neg_le,← tsum_neg]
  apply (hs.neg.tsum_le_tsum (fun n => (neg_le_abs _).trans (he n)) hp).trans
  rw [tsum_mul_right,tsum_geometric_of_lt_one hn hl]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hn _)
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-2*q)]
  linarith

variable (h : Conjugates A B)
include h

theorem mirror_term (k l : ℕ) :
    term A B k l = (mass (A.block k l) - if k = l then 1 else 0)/2 := by
  simp only [term,contraction,h _ _ _ _,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.re_sum,Complex.ofReal_re,mass]

theorem mirror_diagonal (k : ℕ) : -response A k ≤ term A B k k := by
  have he : ‖A.block k k 0 0‖^2 ≤ mass (A.block k k) :=
    single_le_sum (f:=fun p : Mediation.Field.Bit × Mediation.Field.Bit =>
      ‖A.block k k p.1 p.2‖^2) (fun _ _ => by positivity) (mem_univ (0,0))
  rw [population_real,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  rw [mirror_term h,ite_eq_left rfl,response]
  linarith only [he,population_sum A k,sq_nonneg (population A k 0 - 1)]

theorem mirror_coherence : ‖A.block 1 0 1 0‖^2 ≤ 2 * term A B 1 0 := by
  rw [mirror_term h,ite_eq_right (by decide : (1:ℕ) ≠ 0),sub_zero,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact single_le_sum (f:=fun p : Mediation.Field.Bit × Mediation.Field.Bit =>
    ‖A.block 1 0 p.1 p.2‖^2) (fun _ _ => by positivity) (mem_univ (1,0))

theorem mirror_lower (hq : 0 ≤ q) (hu : q ≤ 1/4) :
    (1-q^2) * (-vacuum A + q*‖A.block 1 0 1 0‖^2 -
      q^2*(response A 1 + 16*q)) ≤ Mediation.Field.excess (finalState A B q) 1 := by
  rw [score_eq _ _ hq (by linarith),score,
    ← (weighted_summable A B hq (by linarith)).sum_add_tsum_nat_add 3,first_three]
  apply mul_le_mul_of_nonneg_left _ (by nlinarith : 0 ≤ 1-q^2)
  have h₂ : 0 ≤ term A B 2 0 := by
    rw [mirror_term h,ite_eq_right (by decide : (2:ℕ) ≠ 0),sub_zero]
    exact div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (by norm_num)
  unfold vacuum
  linarith only [mirror_diagonal h 0,mul_le_mul_of_nonneg_left (mirror_coherence h) hq,
    mul_nonneg (sq_nonneg q) h₂,mul_le_mul_of_nonneg_left (mirror_diagonal h 1)
      (sq_nonneg q),negative_tail A B hq hu 3]

end Mediation.Displacement
