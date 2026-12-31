import Mediation.SectorTrial

/-! Exact separation rescaling. Multiplication by a scalar in each
degree preserves orthogonality to each permitted zonal. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

def taper (p : ℕ) (q : ℝ) (X : Pattern) : Pattern := fun i => q^(i-p) • X i

theorem taper_fits {A : Axes} {a : Bool} {p : ℕ} {q : ℝ} (h : 0 ≤ q) (hq : q ≤ 1)
    {T : Finset ℕ} {X : Pattern} (hx : fits A p a T X) :
    fits A p a T (taper p q X) := by
  refine ⟨⟨?_,?_,?_⟩,scale_permitted hx.2 _⟩
  · intro i hi hp
    simp [taper,hx.1.1 i hi hp]
  · intro i hi n hn
    simp [taper,lp.coeFn_smul,hx.1.2.1 i hi n hn]
  · apply le_trans _ hx.1.2.2
    refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [taper,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg h _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h hq)

theorem pascal_scale {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (i j : ℕ) :
    pascal t i j = (s/t)^(i+j+1) * pascal s i j := by
  rw [pascal,pascal,div_pow]
  field_simp

theorem rescale_interaction {p : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {T : Finset ℕ} {X Y : Pattern} (hx : admissible p T X) (hy : admissible p T Y) :
    interaction t T X Y = (s/t)^(2*p+1) *
      interaction s T (taper p (s/t) X) (taper p (s/t) Y) := by
  unfold interaction
  simp only [Finset.mul_sum, taper, map_smul, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  by_cases hi' : i < p
  · simp [hx.1 i hi hi']
  by_cases hj' : j < p
  · simp [hy.1 j hj hj']
  rw [pascal_scale hs ht, show i+j+1 = 2*p+1+(i-p)+(j-p) by omega,
    pow_add, pow_add (s/t) (2*p+1)]
  ring

theorem correlation_scale (A : Axes) (p : ℕ) (a b : Bool) {s t : ℝ} (hs : 2 < s) (h : s ≤ t) :
    correlation A p a b t ≤ (s/t)^(2*p+1) * correlation A p a b s := by
  have hp : 0 < s := by linarith
  have ht := hp.trans_le h
  have hq := (div_pos hp ht).le
  have hq' := (div_le_one ht).mpr h
  apply upper_scores
  intro T X Y hx hy
  rw [rescale_interaction hp ht hx.1 hy.1,abs_mul,abs_of_nonneg (pow_nonneg hq _)]
  exact mul_le_mul_of_nonneg_left (scored hs (taper_fits hq hq' hx) (taper_fits hq hq' hy))
    (pow_nonneg hq _)

theorem correlation_pos (A : Axes) {p : ℕ} (hp : 0 < p) (a b : Bool) {s : ℝ} (hs : 2 < s) :
    0 < correlation A p a b s :=
  (pow_pos (root_pos hs) _).trans_le (hinge_floor A hp a b hs)

theorem tilt_decreases (A : Axes) {p : ℕ} (hp : 0 < p) (a b : Bool) :
    StrictAntiOn (correlation A p a b) (Set.Ioi 2) := by
  intro s hs t _ hst
  have h : 0 < s := lt_trans (by norm_num : (0:ℝ) < 2) hs
  have ht := h.trans hst
  apply lt_of_le_of_lt (correlation_scale A p a b hs hst.le)
  exact mul_lt_of_lt_one_left (correlation_pos A hp a b hs)
    (pow_lt_one₀ (div_nonneg h.le ht.le) ((div_lt_one ht).mpr hst) (by omega))

theorem tilt_contact (A : Axes) {p : ℕ} (hp : 0 < p) (a b : Bool) :
    Tendsto (correlation A p a b) (𝓝[>] 2) (𝓝 1) := by
  have hc : Continuous Mediation.Distance.root := by unfold Mediation.Distance.root; fun_prop
  have he : Mediation.Distance.root 2 = 1 := by norm_num [Mediation.Distance.root]
  have hr : Tendsto Mediation.Distance.root (𝓝[>] 2) (𝓝 1) := he ▸ hc.continuousWithinAt
  have ht := hr.pow (2*p+1)
  rw [one_pow] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht (at_contact p)
    (eventually_mem_nhdsWithin.mono fun _ h => hinge_floor A hp a b h)
    (eventually_mem_nhdsWithin.mono fun _ h => correlation_le A p a b h)

theorem tilt_decay (A : Axes) (p : ℕ) (a b : Bool) :
    Tendsto (correlation A p a b) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (at_infinity p)
    ((eventually_gt_atTop 2).mono fun _ hs => correlation_nonneg A p a b hs)
    ((eventually_gt_atTop 2).mono fun _ hs => correlation_le A p a b hs)

end Mediation.Harmonic
