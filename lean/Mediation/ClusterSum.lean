import Mediation.ClusterRemoval

/-! Recombination of cluster responses in a common number basis. This
uses no information about the phases of terms from different clusters. -/

noncomputable section
namespace Mediation.Krylov
open Finset Mediation.Fock
set_option maxHeartbeats 2600000

variable {n : ℕ} {a : Points n} {δ : ℝ} {S : Idx n → Finset (Idx n)}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def portion (S : Idx n → Finset (Idx n)) (i : Idx n) : ℂ := ((S i).card:ℂ)⁻¹

variable (hs : Partition a δ S)
include hs

theorem portion_bound (i : Idx n) : ‖portion S i‖ ≤ 1 := by
  have hc : 1 ≤ ((S i).card:ℝ) := by
    exact_mod_cast card_pos.mpr (show (S i).Nonempty from ⟨_,hs.center i⟩)
  rw [portion,norm_inv,Complex.norm_natCast]
  exact inv_le_one_of_one_le₀ hc

theorem portion_sum (f : Idx n → E) :
    ∑ i, portion S i • (∑ j ∈ S i, f j) = ∑ j, f j := by
  have he (i : Idx n) : portion S i • (∑ j ∈ S i, f j) =
      ∑ j, if j ∈ S i then portion S i • f j else 0 := by
    rw [Finset.smul_sum,sum_ite_mem,univ_inter]
  simp_rw [he]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  have hh (i : Idx n) : (if j ∈ S i then portion S i • f j else 0) =
      if i ∈ S j then portion S j • f j else 0 := by
    by_cases h : j ∈ S i
    · have h' := hs.same i j h
      rw [ite_eq_left h,ite_eq_left (show i ∈ S j by rw [← h']; exact hs.center i)]
      simp [portion,h']
    have h' : i ∉ S j := fun hi => h ((hs.same j i hi) ▸ hs.center j)
    rw [ite_eq_right h,ite_eq_right h']
  simp_rw [hh]
  rw [sum_ite_mem,univ_inter,sum_const,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,portion,
    mul_inv_cancel₀,one_smul]
  exact_mod_cast (card_pos.mpr (show (S j).Nonempty from ⟨_,hs.center j⟩)).ne'

theorem split_amplitude (b : Points n) (v : Register n) (D : Register n →ₗ[ℂ] E)
    (k h : ℕ) :
    amplitude (sampled b v D) k h = ∑ i, portion S i •
      amplitude (sampled b (mask (S i) v) D) k h := by
  have hc (p l : ℕ) : sampled b v D p l = ∑ i, portion S i •
      sampled b (mask (S i) v) D p l := by
    simp_rw [sampled_mask]
    rw [portion_sum hs,← sampled_mask,mask_univ]
  unfold amplitude
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm (s:=univ)]
  apply sum_congr rfl
  intro j _
  rw [hc,Finset.smul_sum]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

theorem split_term (b : Points n) (v : Register n) (D : Register n →ₗ[ℂ] E)
    (k h : ℕ) :
    probTerm (sampled b v D) k h ≤ (n+1:ℝ) *
      ∑ i, probTerm (sampled b (mask (S i) v) D) k h := by
  let f (i : Idx n) := amplitude (sampled b (mask (S i) v) D) k h
  have he : ‖amplitude (sampled b v D) k h‖ ≤ ∑ i, ‖f i‖ := by
    rw [split_amplitude hs]
    apply norm_sum_le_of_le
    intro i _
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (portion_bound hs i)
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : Idx n => (1:ℝ)) (fun i => ‖f i‖)
  simp [Idx] at hc
  unfold probTerm
  rw [← sum_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) he 2).trans hc)
    (by positivity)

theorem split_score (b : Points n) (v : Register n) (D : Register n →ₗ[ℂ] E)
    {A : Channel} (h : Hits A (sampled b v D)) (k : ℕ)
    (t : Idx n → ℝ) (ht : ∀ i, HasSum (probTerm (sampled b (mask (S i) v) D) k) (t i)) :
    response A k ≤ (n+1:ℝ) * ∑ i, t i := by
  apply hasSum_le (split_term hs b v D k) (h k)
  exact (hasSum_sum (s:=univ) (fun i _ => ht i)).mul_left _

end Mediation.Krylov
