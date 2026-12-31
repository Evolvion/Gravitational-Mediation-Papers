import Mediation.KrylovCut

/-! Estimates along the first column of powers. The first path reaching
row i is unique. All later paths carry at least one small extra factor.
This supplies the leading monic coefficient without a determinant bound. -/

noncomputable section
namespace Mediation.Krylov
open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 2100000

variable {n : ℕ} {δ : ℝ} {T : Op n}

def reach (T : Op n) (i : ℕ) : ℝ := ∏ j ∈ range i, edge T j

theorem reach_nonneg (T : Op n) (i : ℕ) : 0 ≤ reach T i :=
  prod_nonneg fun j _ => edge_nonneg _ j

theorem reach_step (T : Op n) (i : ℕ) :
    reach T (i+1) = edge T i * reach T i := by
  rw [reach,prod_range_succ,mul_comm,reach]

theorem weight_pow (H : Form T δ) (i : ℕ) :
    weight T δ i ^ i ≤ reach T i := by
  rw [← card_range i,← prod_const,card_range]
  apply prod_le_prod₀ (fun _ _ => weight_nonneg H i)
  intro j hj
  exact (weight_mono T δ (Nat.succ_le_of_lt (mem_range.mp hj))).trans (min_le_right _ _)

theorem edge_exact (i j : Idx n) (h : i.val = j.val + 1) :
    edge T j.val = ‖T i j‖ := by
  unfold edge
  rw [dite_eq_left (by omega : j.val < n)]
  rw [show (⟨j.val+1, _⟩ : Idx n) = i from Fin.ext h.symm]

variable (H : Form T δ)
include H

theorem reach_mono (hδ : δ ≤ 1) : Antitone (reach T) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [reach_step]
  exact mul_le_of_le_one_left (reach_nonneg _ _) ((edge_le H _).trans hδ)

theorem path_zero (m : ℕ) (i : Idx n) (hi : m < i.val) : (T^m) i 0 = 0 := by
  induction m generalizing i with
  | zero =>
    rw [pow_zero,Matrix.one_apply,ite_eq_right (by intro h; rw [h] at hi; exact lt_irrefl _ hi)]
  | succ m ih =>
    rw [pow_succ',Matrix.mul_apply]
    apply sum_eq_zero
    intro j _
    by_cases h : j.val+1 < i.val
    · rw [H.hess i j h,zero_mul]
    rw [ih j (by omega),mul_zero]

theorem path_exact (m : ℕ) (i : Idx n) (hi : m = i.val) :
    ‖(T^m) i 0‖ = reach T i.val := by
  induction m generalizing i with
  | zero =>
    have : i = 0 := Fin.ext hi.symm
    simp [this,reach]
  | succ m ih =>
    let j : Idx n := ⟨m,by omega⟩
    rw [pow_succ',Matrix.mul_apply,sum_eq_single j]
    · rw [norm_mul,ih j rfl,← hi,reach_step,← edge_exact i j hi.symm]
    · intro l _ hl
      have h : l.val ≠ m := fun e => hl (Fin.ext e)
      rcases lt_or_gt_of_ne h with h'|h'
      · rw [H.hess i l (by omega),zero_mul]
      rw [path_zero H m l h',mul_zero]
    · simp

theorem path_bound (hδ : δ ≤ 1) (m : ℕ) (i : Idx n) :
    ‖(T^m) i 0‖ ≤ (n+1:ℝ)^m * reach T i.val * (if m = i.val then 1 else δ) := by
  have hd := radius H
  induction m generalizing i with
  | zero =>
    by_cases h : 0 = i.val
    · rw [path_exact H 0 i h,ite_eq_left h,pow_zero,one_mul,mul_one]
    rw [path_zero H 0 i (by omega),norm_zero,ite_eq_right h]
    exact mul_nonneg (mul_nonneg (by positivity) (reach_nonneg _ _)) hd
  | succ m ih =>
    by_cases h : m+1 = i.val
    · rw [path_exact H _ i h,ite_eq_left h,mul_one]
      exact le_mul_of_one_le_left (reach_nonneg _ _)
        (one_le_pow₀ (by simp))
    rw [ite_eq_right h]
    rcases lt_or_gt_of_ne h with hl|hl
    · rw [path_zero H _ i hl,norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (reach_nonneg _ _)) hd
    rw [pow_succ' (n+1:ℝ),mul_assoc,mul_assoc]
    have hsum : ∑ _j : Idx n, (n+1:ℝ)^m * (reach T i.val * δ) =
        (n+1:ℝ) * ((n+1:ℝ)^m * (reach T i.val * δ)) := by simp [Idx]
    rw [← hsum,pow_succ',Matrix.mul_apply]
    apply norm_sum_le_of_le
    intro j _
    rw [norm_mul]
    have hn := reach_nonneg T j.val
    apply (mul_le_mul_of_nonneg_left (ih j) (norm_nonneg _)).trans
    by_cases hj : j.val + 1 < i.val
    · rw [H.hess i j hj,norm_zero,zero_mul]
      exact mul_nonneg (by positivity) (mul_nonneg (reach_nonneg _ _) hd)
    by_cases he : i.val = j.val+1
    · rw [ite_eq_right (by omega : m ≠ j.val),← edge_exact i j he,he,reach_step]
      exact le_of_eq (by ring)
    have h' : (if m = j.val then (1:ℝ) else δ) ≤ 1 := by split <;> simp [hδ]
    apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
      (mul_nonneg (by positivity) hn) h') (norm_nonneg _)).trans
    apply (mul_le_mul (H.small i j)
      (mul_le_mul_of_nonneg_left (reach_mono H hδ (show i.val ≤ j.val by omega))
        (by positivity : 0 ≤ (n+1:ℝ)^m)) (by positivity) hd).trans_eq
    ring

end Mediation.Krylov
