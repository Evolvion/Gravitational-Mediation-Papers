import Mediation.DistanceThreshold

/-! Contact for any finite number of deleted degrees. Intersecting
the first p+1 spectral directions with p homogeneous constraints
also gives a global, explicit lower bound. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

open Mediation.Distance

def firstModes (p : ℕ) : (Fin (p+1) → ℝ) →ₗ[ℝ] Modes where
  toFun x := ∑ i : Fin (p+1), x i • e i.val
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, smul_smul]

theorem first_at (p : ℕ) (x : Fin (p+1) → ℝ) (i : Fin (p+1)) :
    firstModes p x i.val = x i := by
  rw [← coordinate]
  change ⟪e i.val,∑ j : Fin (p+1), x j • e j.val⟫_ℝ = _
  rw [inner_sum]
  simp only [real_inner_smul_right, coordinate]
  simp [e, lp.single_apply, Pi.single_apply, Fin.val_inj]

theorem first_tail (p : ℕ) (x : Fin (p+1) → ℝ) {i : ℕ} (hi : p < i) :
    firstModes p x i = 0 := by
  rw [← coordinate]
  change ⟪e i,∑ j : Fin (p+1), x j • e j.val⟫_ℝ = _
  rw [inner_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [real_inner_smul_right, coordinate]
  simp [e, lp.single_apply, show i ≠ j.val by omega]

theorem intersect (k p : ℕ) (u : Disk) :
    ∃ x : Modes, x ≠ 0 ∧ vanishes p x ∧ ∀ i, p < i → transform k u x i = 0 := by
  let L : (Fin (p+1) → ℝ) →ₗ[ℝ] (Fin p → ℝ) :=
    { toFun := fun x j => transform k u (firstModes p x) j.val
      map_add' := fun x y => by ext; simp
      map_smul' := fun r x => by ext; simp [lp.coeFn_smul] }
  have hk : LinearMap.ker L ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨z,hz,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨transform k u (firstModes p z), ?_, ?_, ?_⟩
  · intro hn
    have hz0 := (map_eq_zero_iff _ (transform k u).injective).mp hn
    apply hne
    funext j
    rw [← first_at p z j, hz0]
    rfl
  · intro i hi
    exact congrFun (LinearMap.mem_ker.mp hz) ⟨i,hi⟩
  · intro i hi
    rw [involutive]
    exact first_tail p z hi

theorem spectral_floor (k p : ℕ) {s : ℝ} (hs : 2 < s) {b : ℝ}
    (hb : ∀ x : Modes, vanishes p x → ⟪block k (radius hs) x,x⟫_ℝ ≤ b * ‖x‖^2) :
    root s ^ (k+1+2*p) ≤ b := by
  let u := radius hs
  obtain ⟨x,hx,hv,hz⟩ := intersect k p u
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hx) 2)
  apply le_trans _ (hb x hv)
  have he := (squares (transform k u x)).mul_left (root s ^ (k+1+2*p))
  rw [LinearIsometry.norm_map] at he
  apply hasSum_le _ he (form k u x x)
  intro i
  by_cases hi : p < i
  · simp [hz i hi]
  rw [mul_assoc, ← sq, value, ← pow_mul, ← pow_add]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (root_pos hs).le (root_lt hs).le (show k+1+2*i ≤ k+1+2*p by omega)) (sq_nonneg _)

theorem interlacing (p : ℕ) {s : ℝ} (hs : 2 < s) : root s ^ (2*p+1) ≤ kappa p s := by
  rw [show 2*p+1 = 0+1+2*p by omega]
  exact spectral_floor 0 p hs (bound p hs)

theorem at_contact (p : ℕ) : Tendsto (kappa p) (𝓝[>] 2) (𝓝 1) := by
  have hc : Continuous root := by unfold root; fun_prop
  have he : root 2 = 1 := by norm_num [root]
  have hr : Tendsto root (𝓝[>] 2) (𝓝 1) := he ▸ hc.continuousWithinAt
  have ht := hr.pow (2*p+1)
  rw [one_pow] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hr
    (eventually_mem_nhdsWithin.mono fun _ h => interlacing p h)
    (eventually_mem_nhdsWithin.mono fun _ h => le_root p h)

theorem at_infinity (p : ℕ) : Tendsto (kappa p) atTop (𝓝 0) := by
  have ht : Tendsto (fun s : ℝ => 1 / (s + (-1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact (eventually_gt_atTop 2).mono fun _ hs => (kappa_pos p hs).le
  filter_upwards [eventually_gt_atTop 2] with s hs
  apply (le_root p hs).trans
  apply (le_div_iff₀ (by linarith)).mpr
  have h : root s + 1/root s = s := inverse hs
  have hh := root_pos hs
  field_simp at h
  nlinarith [root_lt hs]

theorem every_crossing (p : ℕ) {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    ∃ c, transition p b c := by
  obtain ⟨a, ha, hl⟩ := (eventually_mem_nhdsWithin.and
    ((at_contact p).eventually (lt_mem_nhds hb'))).exists
  obtain ⟨d,hd,hr⟩ := ((eventually_gt_atTop a).and
    ((at_infinity p).eventually (gt_mem_nhds hb))).exists
  obtain ⟨c,_,hc⟩ := cross (p := p) (b := b) ha hd hl hr
  exact ⟨c,hc⟩

end Mediation.Harmonic
