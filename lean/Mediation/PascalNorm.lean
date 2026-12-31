import Mediation.CompactBlock

/-! The infimum of finite Rayleigh bounds agrees with the operator
norm of the matrix padded by zeros. The norm is an eigenvalue. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

def cutoff (p : ℕ) : Modes →L[ℝ] Modes :=
  multiplier (fun i => if i < p then 0 else 1) zero_le_one fun i => by split <;> simp

theorem cutoff_at (p : ℕ) (x : Modes) (i : ℕ) :
    cutoff p x i = if i < p then 0 else x i := by
  rw [cutoff, mult_apply]
  split <;> simp

theorem cutoff_vanishes (p : ℕ) (x : Modes) : vanishes p (cutoff p x) :=
  fun i hi => by rw [cutoff_at, ite_eq_left hi]

theorem cutoff_fixed {p : ℕ} {x : Modes} (h : vanishes p x) : cutoff p x = x := by
  apply lp.ext
  funext i
  rw [cutoff_at]
  split
  · exact (h i (by assumption)).symm
  · rfl

theorem cutoff_norm (p : ℕ) (x : Modes) : ‖cutoff p x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num)
  intro i
  rw [cutoff_at]
  split <;> simp

theorem cutoff_inner (p : ℕ) (x y : Modes) :
    ⟪x, cutoff p y⟫_ℝ = ⟪cutoff p x, y⟫_ℝ :=
  mult_symmetric _ _ _ x y

def compressed (p : ℕ) (u : Disk) : Modes →L[ℝ] Modes :=
  (cutoff p).comp ((block 0 u).comp (cutoff p))

theorem compressed_entry (p : ℕ) {s : ℝ} (hs : 2 < s) {i j : ℕ} (hi : p ≤ i) (hj : p ≤ j) :
    compressed p (radius hs) (e i) j = pascal s i j := by
  have he : vanishes p (e i) := by
    intro n hn
    simp [e, lp.single_apply, show n ≠ i by omega]
  rw [compressed, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    cutoff_fixed he, cutoff_at, ite_eq_right (not_lt.mpr hj),
    axial (u := radius hs) (root_pos hs), inverse]

theorem compressed_form (p : ℕ) (u : Disk) (x y : Modes) :
    ⟪compressed p u x, y⟫_ℝ = ⟪block 0 u (cutoff p x), cutoff p y⟫_ℝ :=
  (cutoff_inner p _ _).symm

theorem compressed_symm (p : ℕ) (u : Disk) : (compressed p u).IsSymmetric := by
  intro x y
  change ⟪compressed p u x, y⟫_ℝ = ⟪x, compressed p u y⟫_ℝ
  rw [real_inner_comm _ x, compressed_form, compressed_form, symmetric, real_inner_comm]

theorem compact_compression (p : ℕ) (u : Disk) : IsCompactOperator (compressed p u) :=
  ((compact 0 u).comp_clm (cutoff p)).clm_comp (cutoff p)

theorem norm_bound (A : Modes →L[ℝ] Modes) (x : Modes) :
    ⟪A x, x⟫_ℝ ≤ ‖A‖ * ‖x‖^2 := by
  rw [sq, ← mul_assoc]
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg _))

theorem quotient_nonneg (p : ℕ) {u : Disk} (hu : 0 ≤ u.val) (x : Modes) :
    0 ≤ (compressed p u).rayleighQuotient x := by
  change 0 ≤ ⟪compressed p u x, x⟫_ℝ / ‖x‖ ^ 2
  rw [compressed_form]
  exact div_nonneg (nonnegative _ hu _) (sq_nonneg _)

theorem pascal_norm (p : ℕ) {s : ℝ} (hs : 2 < s) : ‖compressed p (radius hs)‖ = kappa p s := by
  apply le_antisymm
  · rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ (compressed_symm _ _)]
    apply ciSup_le
    intro x
    rw [abs_of_nonneg (quotient_nonneg _ (root_pos hs).le _)]
    change ⟪compressed p (radius hs) x,x⟫_ℝ / ‖x‖^2 ≤ kappa p s
    by_cases hz : x = 0
    · simp [hz, (kappa_pos p hs).le]
    apply (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hz) _)).mpr
    rw [compressed_form]
    exact (bound p hs _ (cutoff_vanishes p x)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (cutoff_norm p x) 2)
        (kappa_pos p hs).le)
  · apply (best p hs _).mpr
    intro x hx
    simpa only [compressed_form, cutoff_fixed hx] using norm_bound (compressed p (radius hs)) x

theorem compact_top (A : Modes →L[ℝ] Modes) (hc : IsCompactOperator A)
    (hs : A.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪A x,x⟫_ℝ) (hn : 0 < ‖A‖) :
    ∃ x : Modes, x ≠ 0 ∧ A x = ‖A‖ • x := by
  rcases hc.hasEigenvalue_or_mem_resolventSet hn.ne' with hv | hr
  · obtain ⟨x,hx⟩ := hv.exists_hasEigenvector
    exact ⟨x, hx.2, hx.apply_eq_smul⟩
  have : Nontrivial Modes := nontrivial_of_ne (e 0) 0 (by
    intro h
    have := e_norm 0
    simp [h] at this)
  have hr' : algebraMap ℝ ℝ ‖A‖ ∈ resolventSet ℝ A := hr
  obtain ⟨δ,hδ,hl⟩ := A.rayleighQuotient_le_of_norm_mem_resolventSet hr'
  have h : ‖A‖ ≤ ‖A‖ - δ := by
    apply le_trans (A.norm_eq_iSup_rayleighQuotient hs).le
    apply ciSup_le
    intro x
    have hpos : 0 ≤ A.rayleighQuotient x := div_nonneg (hp x) (sq_nonneg ‖x‖)
    rw [abs_of_nonneg hpos]
    exact hl _
  linarith

theorem top_mode (p : ℕ) {s : ℝ} (hs : 2 < s) :
    ∃ x : Modes, x ≠ 0 ∧ compressed p (radius hs) x = kappa p s • x := by
  rw [← pascal_norm p hs]
  apply compact_top _ (compact_compression _ _) (compressed_symm _ _)
  · intro x
    rw [compressed_form]
    exact nonnegative _ (root_pos hs).le _
  · rw [pascal_norm]
    exact kappa_pos p hs

end Mediation.Harmonic
