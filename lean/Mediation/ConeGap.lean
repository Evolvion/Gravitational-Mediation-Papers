import Mediation.PascalPeak

/-! Compactness gives a *uniform* loss for nonnegative axial trials
whose image norm is capped below the full Perron value. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

def positiveCone (x : Modes) := ∀ n : ℕ, 0 ≤ x n

theorem only_top {p : ℕ} {s : ℝ} (hs : 2 < s) {x : Modes} (hx : x ≠ 0)
    (hc : positiveCone x) {b : ℝ} (hb : 0 < b)
    (he : compressed p (radius hs) x = b • x) : b = kappa p s := by
  obtain ⟨v,hv,ht⟩ := top_mode p hs
  obtain ⟨i,hi⟩ := modes_ne hx
  have hp : p ≤ i := by
    by_contra! h
    have hh : vanishes p (compressed p (radius hs) x) := cutoff_vanishes _ _
    have hz := hh i h
    rw [he, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hz
    exact hi ((mul_eq_zero.mp hz).resolve_left hb.ne')
  have hv' : 0 < magnitude v i := abs_pos.mpr (top_ne_zero hs hv ht hp)
  have hh : 0 < ⟪x,magnitude v⟫_ℝ := (mul_pos (lt_of_le_of_ne (hc i) hi.symm) hv').trans_le
    (le_hasSum (dot x (magnitude v)) i fun j _ => mul_nonneg (hc j) (abs_nonneg _))
  have hs' : ⟪compressed p (radius hs) x, magnitude v⟫_ℝ =
      ⟪x, compressed p (radius hs) (magnitude v)⟫_ℝ := compressed_symm _ _ _ _
  rw [he,top_magnitude hs ht,real_inner_smul_left,real_inner_smul_right] at hs'
  exact mul_right_cancel₀ hh.ne' hs'

theorem near_direction {A : Modes →L[ℝ] Modes} {x : Modes} {b δ : ℝ} (hb : 0 < b)
    (hx : ‖x‖ ≤ 1) (ha : ‖A x‖ ≤ b) (h : b - δ ≤ ⟪A x,x⟫_ℝ) :
    ‖A x - b • x‖ ≤ Real.sqrt (2*b*δ) := by
  apply Real.le_sqrt_of_sq_le
  rw [norm_sub_sq_real,real_inner_smul_right]
  have hw : ‖b • x‖ ≤ b := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb]
    exact mul_le_of_le_one_right hb.le hx
  linarith only [mul_le_mul_of_nonneg_left h hb.le,pow_le_pow_left₀ (norm_nonneg _) hw 2,
    pow_le_pow_left₀ (norm_nonneg _) ha 2]

theorem cone_closed {u : ℕ → Modes} {x : Modes} (h : Tendsto u atTop (𝓝 x))
    (hu : ∀ i, positiveCone (u i)) : positiveCone x := by
  intro j
  rw [← coordinate]
  apply ge_of_tendsto ((tendsto_const_nhds (x := e j)).inner h)
  exact Eventually.of_forall fun i => by rw [coordinate]; exact hu i j

theorem compact_cone {A : Modes →L[ℝ] Modes} (ha : IsCompactOperator A)
    {b : ℝ} (hb : 0 < b) (u : ℕ → Modes)
    (hc : ∀ i, positiveCone (u i)) (hx : ∀ i, ‖u i‖ ≤ 1)
    (hn : ∀ i, ‖A (u i)‖ ≤ b)
    (hf : ∀ i : ℕ, b - 1/((i:ℝ)+1) ≤ ⟪A (u i),u i⟫_ℝ) :
    ∃ x : Modes, x ≠ 0 ∧ positiveCone x ∧ A x = b • x := by
  have h0 : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n => A (u n) - b • u n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht := ((tendsto_const_nhds (x := 2*b)).mul h0).sqrt
    rw [mul_zero,Real.sqrt_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => norm_nonneg _) (fun i => near_direction hb (hx i) (hn i) (hf i))
  obtain ⟨y,_,φ,hφ,hy⟩ := (ha.isCompact_closure_image_closedBall 1).tendsto_subseq
    (x := fun n => A (u n)) (fun n => subset_closure ⟨u n,by
      rw [Metric.mem_closedBall,dist_zero_right]; exact hx n, rfl⟩)
  have h2 := (hy.sub (h1.comp hφ.tendsto_atTop)).const_smul b⁻¹
  simp only [Function.comp_def,sub_sub_cancel,sub_zero, inv_smul_smul₀ hb.ne'] at h2
  let x := b⁻¹ • y
  have ht : Tendsto (fun i => u (φ i)) atTop (𝓝 x) := h2
  have hg := (A.continuous.tendsto x).comp ht
  have he : A x = y := tendsto_nhds_unique hg hy
  refine ⟨x,?_,cone_closed ht (fun i => hc (φ i)),?_⟩
  · intro hz
    have hh := (tendsto_const_nhds (x := b)).sub (h0.comp hφ.tendsto_atTop)
    have hle := le_of_tendsto_of_tendsto hh (hg.inner (𝕜 := ℝ) ht)
      (Eventually.of_forall fun i => hf (φ i))
    rw [sub_zero,hz,map_zero,inner_zero_left] at hle
    exact hb.not_ge hle
  · rw [he]
    exact (smul_inv_smul₀ hb.ne' _).symm

theorem cone_gap {p : ℕ} {s : ℝ} (hs : 2 < s) {b : ℝ} (hb : 0 < b)
    (ht : b < kappa p s) : ∃ c < b, ∀ x : Modes, positiveCone x → ‖x‖ ≤ 1 →
      ‖compressed p (radius hs) x‖ ≤ b → ⟪compressed p (radius hs) x,x⟫_ℝ ≤ c := by
  by_contra! h
  have hh (i : ℕ) := h (b - 1/((i:ℝ)+1)) (by linarith [show 0 < 1 / ((i:ℝ)+1) by positivity])
  choose u hu hx hn hf using hh
  obtain ⟨x,hx',hc,he⟩ :=
    compact_cone (compact_compression p (radius hs)) hb u hu hx hn (fun i => (hf i).le)
  exact ht.ne (only_top hs hx' hc hb he)

end Mediation.Harmonic
