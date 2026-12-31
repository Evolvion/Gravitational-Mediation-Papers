import Mediation.OrientationScale

/-! A common Lipschitz estimate for all orientation choices, obtained
by comparing the entries to a matrix at a smaller separation. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

theorem scalar_mixed {p : ℕ} {s : ℝ} (hs : 2 < s) {T : Finset ℕ}
    {X Y : Pattern} (hx : admissible p T X) (hy : admissible p T Y) :
    ∑ i ∈ T, ∑ j ∈ T, pascal s i j * (‖X i‖ * ‖Y j‖) ≤ 1 := by
  have hh {Z : Pattern} (hz : admissible p T Z) :
      energy s T (fun i => ‖Z i‖) ≤ 1 := by
    have ha : allowed p T (fun i => ‖Z i‖) :=
      fun i hi hp => norm_eq_zero.mpr (hz.1 i hi hp)
    exact (optimal p hs _ _ ha).trans ((mul_le_of_le_one_right (kappa_pos p hs).le hz.2.2).trans
      ((le_root p hs).trans (root_lt hs).le))
  have h0 := nonnegative 0 (u := radius hs) (root_pos hs).le
    (synth T (fun i => ‖X i‖ - ‖Y i‖))
  rw [pairing_eq hs] at h0
  let B (U V : Pattern) := ∑ i ∈ T, ∑ j ∈ T, pascal s i j * ‖U i‖ * ‖V j‖
  have h1 : B Y X = B X Y := by
    unfold B
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pascal,pascal,Nat.add_comm j i,Nat.choose_symm_add]
    ring
  have hd : energy s T (fun i => ‖X i‖ - ‖Y i‖) =
      energy s T (fun i => ‖X i‖) - B X Y - B Y X + energy s T (fun i => ‖Y i‖) := by
    simp only [energy,B,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hd,h1] at h0
  simp only [← mul_assoc]
  change B X Y ≤ 1
  linarith only [h0,hh hx,hh hy]

theorem entry_convex {r s t : ℝ} (hr : 2 < r) (hs : r < s) (ht : s ≤ t) (i j : ℕ) :
    |pascal s i j - pascal t i j| ≤ ((t-s)/(t-r)) * pascal r i j := by
  have hp : 0 < r := by linarith
  have hp' := hp.trans hs
  have hp'' := hp'.trans_le ht
  have ht' : 0 < t-r := by linarith
  have hcomp : pascal t i j ≤ pascal s i j := by
    rw [pascal_scale hp' hp'']
    exact mul_le_of_le_one_left (pascal_pos hp' _ _).le
      (pow_le_one₀ (div_pos hp' hp'').le ((div_le_one hp'').mpr ht))
  rw [abs_of_nonneg (sub_nonneg.mpr hcomp)]
  let a := (t-s)/(t-r)
  let b := (s-r)/(t-r)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr ht) ht'.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hs.le) ht'.le
  have hab : a + b = 1 := by unfold a b; field_simp; ring
  have he : a*r + b*t = s := by unfold a b; field_simp; ring
  have hn := (convexOn_zpow (𝕜 := ℝ) (-((i+j+1 : ℕ) : ℤ))).2
    (show r ∈ Set.Ioi 0 from hp) (show t ∈ Set.Ioi 0 from hp'') ha hb hab
  simp only [zpow_neg, zpow_natCast, smul_eq_mul, he] at hn
  have hm := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) ((i+j).choose i))
  have h2 := mul_le_of_le_one_left (pascal_pos hp'' i j).le (show b ≤ 1 by linarith)
  change pascal s i j - pascal t i j ≤ a * pascal r i j
  simp only [pascal,div_eq_mul_inv] at h2 ⊢
  linarith only [hm,h2]

theorem moving_array {p : ℕ} {r s t : ℝ} (hr : 2 < r) (hs : r < s) (ht : s ≤ t)
    {T : Finset ℕ} {X Y : Pattern} (hx : admissible p T X) (hy : admissible p T Y) :
    |interaction s T X Y - interaction t T X Y| ≤ (t-s)/(t-r) := by
  have ha : 0 ≤ (t-s)/(t-r) := div_nonneg (by linarith) (by linarith)
  apply le_trans _ (mul_le_of_le_one_right ha (scalar_mixed hr hx hy))
  simp only [interaction, ← Finset.sum_sub_distrib, ← sub_mul, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul, ← mul_assoc ((t-s)/(t-r))]
  apply mul_le_mul (entry_convex hr hs ht i j) _ (abs_nonneg _)
    (mul_nonneg ha (pascal_pos (by linarith) _ _).le)
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (angular_norm _ _) (angular_norm _ _)
    (norm_nonneg _) (norm_nonneg _))

theorem tilt_modulus (A : Axes) {p : ℕ} (hp : 0 < p) (a b : Bool)
    {r s t : ℝ} (hr : 2 < r) (hs : r < s) (ht : s ≤ t) :
    |correlation A p a b s - correlation A p a b t| ≤ (t-s)/(t-r) := by
  have hs' := hr.trans hs
  have ht' := hs'.trans_le ht
  have h := (tilt_decreases A hp a b).antitoneOn hs' ht' ht
  rw [abs_of_nonneg (sub_nonneg.mpr h),sub_le_iff_le_add]
  apply upper_scores
  intro T X Y hx hy
  have hh := (abs_sub_abs_le_abs_sub _ _).trans (moving_array hr hs ht hx.1 hy.1)
  linarith only [hh,scored ht' hx hy]

theorem tilt_continuous (A : Axes) {p : ℕ} (hp : 0 < p) (a b : Bool) :
    ContinuousOn (correlation A p a b) (Set.Ioi 2) := by
  intro s hs
  obtain ⟨r,hr,hrs⟩ := exists_between (show 2 < s from hs)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min (s-r) (ε*(s-r)),lt_min (by linarith) (mul_pos hε (by linarith)), ?_⟩
  intro t _ ht
  rw [Real.dist_eq,lt_min_iff] at ht
  rw [Real.dist_eq]
  have hrt : r < t := by linarith only [(abs_lt.mp ht.1).1]
  rcases le_total s t with h|h
  · rw [abs_sub_comm]
    apply lt_of_le_of_lt (tilt_modulus A hp a b hr hrs h)
    apply (div_lt_iff₀ (by linarith : 0 < t-r)).mpr
    exact (lt_of_le_of_lt (le_abs_self _) ht.2).trans_le
      (mul_le_mul_of_nonneg_left (by linarith) hε.le)
  · apply lt_of_le_of_lt (tilt_modulus A hp a b hr hrt h)
    apply (div_lt_iff₀ (by linarith : 0 < s-r)).mpr
    exact lt_of_le_of_lt (by rw [abs_sub_comm]; exact le_abs_self _) ht.2

end Mediation.Harmonic
