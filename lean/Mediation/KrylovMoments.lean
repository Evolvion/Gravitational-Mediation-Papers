import Mediation.KrylovPaths

/-! Simultaneous recovery of all weighted decoder columns from the
vacuum moments. Summing the error bounds and absorbing one common
remainder preserves the exact leading coefficient at every row. -/

noncomputable section
namespace Mediation.Krylov
open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 2600000

variable {n : ℕ} {δ e : ℝ} {T : Op n}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Idx n → E}

def view (D : Idx n → E) (Y : Op n) : E := ∑ i, Y i 0 • D i

def Moments (T : Op n) (D : Idx n → E) (e : ℝ) : Prop :=
  ∀ i : Idx n, ‖view D (T ^ i.val)‖ ≤ Real.sqrt i.val.factorial * Real.sqrt e

def rawMass (T : Op n) (D : Idx n → E) := ∑ i, ‖D i‖ * reach T i.val

def gain (n : ℕ) (δ : ℝ) := (n+1:ℝ)^n * δ

def smallRadius (n : ℕ) (δ : ℝ) : Prop :=
  δ ≤ 1 ∧ (n+1:ℝ)*gain n δ ≤ 1/2

def coefficient (n : ℕ) (δ : ℝ) (i : ℕ) :=
  Real.sqrt i.factorial + gain n δ * (2*(n+1:ℝ) * Real.sqrt n.factorial)

omit [NormedSpace ℂ E] in
theorem mass_nonneg (T : Op n) (D : Idx n → E) : 0 ≤ rawMass T D :=
  sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (reach_nonneg _ _)

theorem coefficient_nonneg (n : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (i : ℕ) :
    0 ≤ coefficient n δ i := by
  unfold coefficient gain
  positivity

omit [NormedSpace ℂ E] in
theorem norm_term (f : Idx n → E) (i : Idx n) :
    ‖f i‖ ≤ ‖∑ j, f j‖ + ∑ j ∈ univ.erase i, ‖f j‖ := by
  have he : f i = ∑ j, f j - ∑ j ∈ univ.erase i, f j := by
    rw [sum_erase_eq_sub (mem_univ i),sub_sub_cancel]
  exact (congrArg norm he).trans_le ((norm_sub_le _ _).trans
    (add_le_add_right (norm_sum_le _ _) _))

variable (H : Form T δ) (hδ : smallRadius n δ) (M : Moments T D e)
include H hδ M

theorem raw_error (i : Idx n) :
    ‖D i‖ * reach T i.val ≤ Real.sqrt i.val.factorial * Real.sqrt e + gain n δ * rawMass T D := by
  have hd := radius H
  have h := norm_term (fun j => (T^i.val) j 0 • D j) i
  rw [norm_smul,path_exact H _ i rfl,mul_comm (reach T i.val)] at h
  apply h.trans
  apply add_le_add (M i)
  unfold rawMass
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset i _)
    (fun j _ _ => mul_nonneg (show 0 ≤ gain n δ by unfold gain; positivity)
      (mul_nonneg (norm_nonneg _) (reach_nonneg _ _))))
  apply sum_le_sum
  intro j hj
  rw [norm_smul]
  have hi : i.val ≠ j.val := fun h => (mem_erase.mp hj).1 (Fin.ext h.symm)
  have he := path_bound H hδ.1 i.val j
  rw [ite_eq_right hi] at he
  apply (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans
  have hn := pow_le_pow_right₀ (by simp : (1:ℝ) ≤ n+1) (show i.val ≤ n by omega)
  unfold gain
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hn (reach_nonneg T j.val)) hd) (norm_nonneg _)).trans_eq
  ring

theorem raw_bound : rawMass T D ≤ 2*(n+1:ℝ)*Real.sqrt n.factorial*Real.sqrt e := by
  have hh (i : Idx n) : ‖D i‖ * reach T i.val ≤ Real.sqrt n.factorial * Real.sqrt e +
      gain n δ * rawMass T D := by
    apply (raw_error H hδ M i).trans
    have h : (i.val.factorial:ℝ) ≤ n.factorial := by
      exact_mod_cast Nat.factorial_le (show i.val ≤ n by omega)
    exact add_le_add_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h)
      (Real.sqrt_nonneg _)) _
  have hs := sum_le_sum (s:=univ) (fun i _ => hh i)
  simp only [sum_const,card_univ,Idx,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at hs
  change rawMass T D ≤ _ at hs
  linarith only [hs,mul_le_mul_of_nonneg_right hδ.2 (mass_nonneg T D)]

theorem recover (i : Idx n) :
    ‖D i‖ * reach T i.val ≤ coefficient n δ i.val * Real.sqrt e := by
  have hd := radius H
  apply (raw_error H hδ M i).trans
  apply (add_le_add_right
    (mul_le_mul_of_nonneg_left (raw_bound H hδ M)
      (show 0 ≤ gain n δ by unfold gain; positivity))
    (Real.sqrt i.val.factorial * Real.sqrt e)).trans_eq
  unfold coefficient
  ring

end Mediation.Krylov
