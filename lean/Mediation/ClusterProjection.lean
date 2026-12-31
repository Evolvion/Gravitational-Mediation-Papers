import Mediation.ClusterSeparation

/-! A quantitative substitute for convergence of translated subspaces.
Two affine factors summing to one eliminate a far point and a near point,
respectively. Iterating recovers each cluster's vacuum moments using only
finitely many moments of the whole detector. No distance within a cluster
appears in a denominator. -/

noncomputable section
namespace Mediation.Krylov
open Finset
set_option maxHeartbeats 3200000

variable {I : Type*} [DecidableEq I]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def moment (a : I → ℂ) (u : I → E) (s : Finset I) (k : ℕ) :=
  ∑ i ∈ s, a i ^ k • u i

def trim (a : I → ℂ) (u : I → E) (i j : I) (l : I) :=
  ((a i-a j)⁻¹ * (a l-a j)) • u l

def spread (τ : ℝ) := 1 + 2/τ

theorem trim_erase (a : I → ℂ) (u : I → E) (i j : I) (s : Finset I) (k : ℕ) :
    moment a (trim a u i j) (s.erase j) k = moment a (trim a u i j) s k := by
  by_cases hj : j ∈ s
  · rw [moment,moment,sum_erase_eq_sub hj]
    simp [trim]
  rw [erase_eq_of_notMem hj]

omit [DecidableEq I] in
theorem trim_moment (a : I → ℂ) (u : I → E) (i j : I) (s : Finset I) (k : ℕ) :
    moment a (trim a u i j) s k = (a i-a j)⁻¹ •
      (moment a u s (k+1) - a j • moment a u s k) := by
  unfold moment
  rw [Finset.smul_sum,← sum_sub_distrib,Finset.smul_sum]
  apply sum_congr rfl
  intro l _
  rw [trim,smul_smul,smul_smul,← sub_smul,smul_smul]
  congr 1
  ring

omit [DecidableEq I] in
theorem trim_add (a : I → ℂ) (u : I → E) (i j : I) (s : Finset I) (k : ℕ)
    (h : a i-a j ≠ 0) :
    moment a (trim a u i j) s k + moment a (trim a u j i) s k = moment a u s k := by
  unfold moment
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  have he : (a i-a j)⁻¹ * (a l-a j) + (a j-a i)⁻¹ * (a l-a i) = 1 := by
    rw [← neg_sub (a i) (a j),inv_neg,neg_mul,← sub_eq_add_neg,← mul_sub]
    rw [show (a l-a j)-(a l-a i) = a i-a j by ring,inv_mul_cancel₀ h]
  rw [← smul_add,trim,trim,← add_smul,he,one_smul]

omit [DecidableEq I] in
theorem trim_bound {R τ : ℝ} (hτ : 0 < τ) (hR : 0 ≤ R)
    {a : I → ℂ} {i j : I} (hij : τ ≤ ‖a i-a j‖) (hj : ‖a j‖ ≤ ‖a i-a j‖ + 1)
    {u : I → E} {s t : Finset I} {k : ℕ}
    (h₀ : ‖moment a u s k + moment a u t k‖ ≤ R)
    (h₁ : ‖moment a u s (k+1) + moment a u t (k+1)‖ ≤ R) :
    ‖moment a (trim a u i j) s k + moment a (trim a u i j) t k‖ ≤ spread τ * R := by
  have hh := hτ.trans_le hij
  rw [trim_moment,trim_moment,← smul_add,sub_add_sub_comm,← smul_add,norm_smul,norm_inv]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans
  rw [norm_smul]
  apply (mul_le_mul_of_nonneg_left
    (add_le_add h₁ (mul_le_mul hj h₀ (norm_nonneg _) (by positivity))) (by positivity)).trans
  have h : ‖a i-a j‖⁻¹ * (R + (‖a i-a j‖ + 1)*R) = spread ‖a i-a j‖ * R := by
    unfold spread
    field_simp
    ring
  rw [h]
  exact mul_le_mul_of_nonneg_right (add_le_add_right
    (div_le_div_of_nonneg_left (by norm_num) hτ hij) _) hR

theorem project_moment {a : I → ℂ} {τ R : ℝ} (hτ : 0 < τ)
    (m : ℕ) (s t : Finset I) (hc : s.card+t.card ≤ m)
    (hs : ∀ i ∈ s, ‖a i‖ ≤ 1) (hg : ∀ i ∈ s, ∀ j ∈ t, τ ≤ ‖a i-a j‖)
    (u : I → E) (k : ℕ) (hR : 0 ≤ R)
    (hu : ∀ l, l ≤ k+m → ‖moment a u s l + moment a u t l‖ ≤ R) :
    ‖moment a u s k‖ ≤ (2*spread τ)^m * R := by
  have hsp : 1 ≤ spread τ := le_add_of_nonneg_right (by positivity)
  have hc' : 1 ≤ 2*spread τ := by linarith
  induction m generalizing s t u R with
  | zero =>
    have he : s = ∅ := card_eq_zero.mp (by omega)
    simp [he,moment,hR]
  | succ m ih =>
    rcases s.eq_empty_or_nonempty with h|⟨i,hi⟩
    · simp only [h,moment,sum_empty,norm_zero]
      exact mul_nonneg (pow_nonneg (by linarith) _) hR
    rcases t.eq_empty_or_nonempty with h|⟨j,hj⟩
    · have he := hu k (by omega)
      simp only [h,moment,sum_empty,add_zero] at he
      exact he.trans (le_mul_of_one_le_left hR (one_le_pow₀ hc'))
    have hd := hg i hi j hj
    have hne := ne_of_gt (hτ.trans_le hd)
    have hR' : 0 ≤ spread τ * R := mul_nonneg (by linarith) hR
    have h₁ : ‖moment a (trim a u i j) s k‖ ≤ (2*spread τ)^m * (spread τ * R) := by
      apply ih s (t.erase j) _ hs _ _ hR'
      · intro l hl
        rw [trim_erase]
        apply trim_bound hτ hR hd _ (hu _ (by omega)) (hu _ (by omega))
        have hh := norm_sub_norm_le (a j) (a i)
        rw [norm_sub_rev] at hh
        linarith only [hh,hs i hi]
      · have := card_pos.mpr (show t.Nonempty from ⟨_,hj⟩)
        rw [card_erase_of_mem hj]
        omega
      · exact fun b hb c hc => hg b hb c (mem_of_mem_erase hc)
    have h₂ : ‖moment a (trim a u j i) s k‖ ≤ (2*spread τ)^m * (spread τ * R) := by
      rw [← trim_erase]
      apply ih (s.erase i) t _ (fun b hb => hs b (mem_of_mem_erase hb)) _ _ hR'
      · intro l hl
        rw [trim_erase]
        have hd' : τ ≤ ‖a j-a i‖ := by rw [norm_sub_rev]; exact hd
        exact trim_bound hτ hR hd' ((hs i hi).trans (le_add_of_nonneg_left (norm_nonneg _)))
          (hu _ (by omega)) (hu _ (by omega))
      · have := card_pos.mpr (show s.Nonempty from ⟨_,hi⟩)
        rw [card_erase_of_mem hi]
        omega
      · exact fun b hb => hg b (mem_of_mem_erase hb)
    rw [← trim_add a u i j s k (norm_ne_zero_iff.mp hne)]
    apply (norm_add_le _ _).trans
    apply (add_le_add h₁ h₂).trans_eq
    ring

end Mediation.Krylov
