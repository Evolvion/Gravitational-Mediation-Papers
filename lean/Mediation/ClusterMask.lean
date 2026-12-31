import Mediation.ClusterProjection

/-! Masking a subset of the control and moving its center. The separated
moment estimate costs only a dimension and separation dependent constant. -/

noncomputable section
namespace Mediation.Krylov
open Finset Mediation.Fock
set_option maxHeartbeats 2600000

variable {n : ℕ} {a : Points n} {v : Register n} {δ : ℝ} {S : Idx n → Finset (Idx n)}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Register n →ₗ[ℂ] E}

def shifted (a : Points n) (c : ℂ) : Points n := fun i => a i - c

def mask (s : Finset (Idx n)) (v : Register n) : Register n :=
  WithLp.toLp 2 fun i => if i ∈ s then v i else 0

def atoms (v : Register n) (D : Register n →ₗ[ℂ] E) (i : Idx n) : E :=
  v i • D (EuclideanSpace.single i 1)

theorem mask_apply (s : Finset (Idx n)) (v : Register n) (i : Idx n) :
    mask s v i = if i ∈ s then v i else 0 := rfl

theorem mask_univ (v : Register n) : mask univ v = v := by
  ext i
  simp [mask_apply]

theorem mask_bound (s : Finset (Idx n)) (v : Register n) : ‖mask s v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply sum_le_sum
  intro i _
  rw [mask_apply]
  split <;> simp

theorem mask_label (a : Points n) (v : Register n) (s : Finset (Idx n)) (p h : ℕ) :
    label a (mask s v) p h = ∑ i ∈ s,
      (star (a i)^p * a i^h) • v i • EuclideanSpace.single i 1 := by
  ext i
  simp only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,EuclideanSpace.single,PiLp.single_apply,
    smul_eq_mul,label,mask_apply,Complex.star_def]
  by_cases hi : i ∈ s
  · rw [sum_eq_single_of_mem i hi]
    · simp [hi]
    · intro j _ hj
      simp [Ne.symm hj]
  rw [ite_eq_right hi,mul_zero]
  symm
  apply sum_eq_zero
  intro j hj
  simp [show i ≠ j from fun he => hi (he ▸ hj)]

theorem sampled_mask (a : Points n) (v : Register n) (D : Register n →ₗ[ℂ] E)
    (s : Finset (Idx n)) (p h : ℕ) :
    sampled a (mask s v) D p h = ∑ i ∈ s,
      (star (a i)^p * a i^h) • atoms v D i := by
  simp only [sampled,mask_label,map_sum,map_smul,atoms]

theorem masked_moment (a : Points n) (v : Register n) (D : Register n →ₗ[ℂ] E)
    (s : Finset (Idx n)) (k : ℕ) :
    sampled a (mask s v) D 0 k = moment a (atoms v D) s k := by
  simp only [sampled_mask,pow_zero,one_mul,moment]

theorem moment_cost {W : ℕ → ℕ → E} {A : Channel} (h : Hits A W) (l : ℕ) :
    ‖W 0 l‖ ≤ Real.sqrt l.factorial * Real.sqrt (vacuum A) := by
  have he := (h 0).summable.le_tsum l (fun j _ => term_nonneg _ _ j)
  rw [(h 0).tsum_eq,vacuum_component] at he
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt
    (show 0 ≤ vacuum A from response_nonneg A 0),mul_comm]
  exact (div_le_iff₀ (by positivity)).mp he

def price (n : ℕ) (δ : ℝ) :=
  (2*spread (gap n δ))^(n+1) * Real.sqrt (2*n+1).factorial

theorem price_nonneg (n : ℕ) (hd : 0 < δ) : 0 ≤ price n δ := by
  have := gap_pos n hd
  unfold price spread
  positivity

theorem cluster_moment (hd : 0 < δ) (hu : δ ≤ 1) (hs : Partition a δ S) (i : Idx n)
    {A : Channel} (h : Hits A (sampled (shifted a (a i)) v D)) (j : ℕ) (hj : j ≤ n) :
    ‖sampled (shifted a (a i)) (mask (S i) v) D 0 j‖ ≤
      price n δ * Real.sqrt (vacuum A) := by
  rw [masked_moment,price,mul_assoc]
  apply project_moment (gap_pos n hd) (n+1) (S i) (S i)ᶜ
  · simp [Idx]
  · exact fun b hb => (hs.near _ _ hb).trans hu
  · intro b hb c hc
    simp only [shifted,sub_sub_sub_cancel_right]
    exact hs.far i b c hb (mem_compl.mp hc)
  · positivity
  · intro l hl
    have hh := moment_cost h l
    rw [← mask_univ v,masked_moment] at hh
    unfold moment at hh ⊢
    rw [sum_add_sum_compl]
    apply hh.trans
    have hf : (l.factorial:ℝ) ≤ (2*n+1).factorial := by
      exact_mod_cast Nat.factorial_le (show l ≤ 2*n+1 by omega)
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hf) (Real.sqrt_nonneg _)

end Mediation.Krylov
