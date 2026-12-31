import Mediation.PascalPeak

/-! A strict loss in even one surviving coordinate lowers the norm.
This works for any diagonal contraction, with no numerical estimate
of the splitting between the leading eigenvalues. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

def Contracts (a : ℕ → ℝ) : Prop := ∀ i, |a i| ≤ 1

def damp {a : ℕ → ℝ} (ha : Contracts a) : Modes →L[ℝ] Modes :=
  multiplier a zero_le_one ha

@[simp] theorem damp_at {a : ℕ → ℝ} (ha : Contracts a) (x : Modes) (i : ℕ) :
    damp ha x i = a i * x i := rfl

theorem damp_inner {a : ℕ → ℝ} (ha : Contracts a) (x y : Modes) :
    ⟪x,damp ha y⟫_ℝ = ⟪damp ha x,y⟫_ℝ := mult_symmetric _ _ _ _ _

theorem damp_mod {a : ℕ → ℝ} (ha : Contracts a) (x : Modes) (i : ℕ) :
    |damp ha x i| ≤ |x i| := by
  rw [damp_at, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (ha i)

theorem damp_norm {a : ℕ → ℝ} (ha : Contracts a) (x : Modes) : ‖damp ha x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num)
  intro i
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact damp_mod ha x i

theorem norm_loss {a : ℕ → ℝ} (ha : Contracts a) {x : Modes} {i : ℕ}
    (hi : |a i| < 1) (hx : x i ≠ 0) : ‖damp ha x‖^2 < ‖x‖^2 := by
  apply hasSum_lt _ _ (squares (damp ha x)) (squares x) (i := i)
  · intro j
    exact sq_le_sq.mpr (damp_mod ha x j)
  · rw [sq_lt_sq, damp_at, abs_mul]
    exact mul_lt_of_lt_one_left (abs_pos.mpr hx) hi

def damped (p : ℕ) (u : Disk) {a : ℕ → ℝ} (ha : Contracts a) : Modes →L[ℝ] Modes :=
  (damp ha).comp ((compressed p u).comp (damp ha))

theorem damped_form (p : ℕ) (u : Disk) {a : ℕ → ℝ} (ha : Contracts a) (x y : Modes) :
    ⟪damped p u ha x,y⟫_ℝ = ⟪compressed p u (damp ha x),damp ha y⟫_ℝ :=
  (damp_inner ha _ _).symm

theorem damped_peak (p : ℕ) {s : ℝ} (hs : 2 < s) {a : ℕ → ℝ} (ha : Contracts a)
    (hn : 0 < ‖damped p (radius hs) ha‖) :
    ∃ x : Modes, x ≠ 0 ∧ damped p (radius hs) ha x = ‖damped p (radius hs) ha‖ • x := by
  apply compact_top _ _ _ _ hn
  · exact ((compact_compression _ _).comp_clm (damp ha)).clm_comp (damp ha)
  · intro x y
    change ⟪damped p (radius hs) ha x,y⟫_ℝ = ⟪x,damped p (radius hs) ha y⟫_ℝ
    rw [real_inner_comm _ x, damped_form, damped_form, compressed_form, compressed_form,
      symmetric, real_inner_comm]
  · intro x
    rw [damped_form, compressed_form]
    exact nonnegative _ (root_pos hs).le _

theorem strict_loss {p : ℕ} {s : ℝ} (hs : 2 < s) {a : ℕ → ℝ} (ha : Contracts a)
    {i : ℕ} (hi : p ≤ i) (hd : |a i| < 1) :
    ‖damped p (radius hs) ha‖ < kappa p s := by
  by_contra! hle
  have hk := kappa_pos p hs
  obtain ⟨x,hx,he⟩ := damped_peak p hs ha (hk.trans_le hle)
  have he' : ⟪compressed p (radius hs) (damp ha x), damp ha x⟫_ℝ =
      ‖damped p (radius hs) ha‖ * ‖x‖^2 := by
    rw [← damped_form, he, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have h1 := norm_bound (compressed p (radius hs)) (damp ha x)
  rw [pascal_norm, he'] at h1
  have h2 := (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖x‖)).trans h1
  have hn := le_of_mul_le_mul_left h2 hk
  have hnz : damp ha x ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hn
    linarith [pow_pos (norm_pos_iff.mpr hx) 2]
  have hd' : compressed p (radius hs) (damp ha x) = kappa p s • damp ha x := by
    rw [← pascal_norm p hs]
    apply maximal_eq
    rw [he', pascal_norm]
    exact mul_le_mul hle (pow_le_pow_left₀ (norm_nonneg _) (damp_norm ha _) 2)
      (sq_nonneg _) (norm_nonneg _)
  have hxi : x i ≠ 0 := by
    intro hz
    apply top_ne_zero hs hnz hd' hi
    rw [damp_at, hz, mul_zero]
  exact (norm_loss ha hd hxi).not_ge hn

end Mediation.Harmonic
