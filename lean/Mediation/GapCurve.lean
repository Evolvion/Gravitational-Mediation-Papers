import Mediation.Rayleigh
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Mul

/-! Convexity, continuity and quantitative strict decrease of the sharp
constant directly from the entries. No spectral continuity is assumed. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

theorem compare_terms {p : ℕ} {r s t a b : ℝ} (hr : 2 < r) (hs : 2 < s) (ht : 2 < t)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ i j, p ≤ i → p ≤ j → pascal r i j ≤ a * pascal s i j + b * pascal t i j) :
    kappa p r ≤ a * kappa p s + b * kappa p t := by
  apply minimal
  intro T x hx
  let y (i : ℕ) := |x i|
  have hy : allowed p T y := fun i hi h' => by simp [y, hx i hi h']
  have hz : ∑ i ∈ T, y i ^ 2 = ∑ i ∈ T, x i ^ 2 := by simp [y]
  calc
    energy r T x ≤ a * energy s T y + b * energy t T y := by
      unfold energy
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
      by_cases hi' : i < p
      · simp [y,hx i hi hi']
      by_cases hj' : j < p
      · simp [y,hx j hj hj']
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (pascal_pos (by linarith : 0 < r) i j)]
      have hc := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (h i j (by omega) (by omega)) (abs_nonneg (x i)))
        (abs_nonneg (x j))
      unfold y
      linarith only [hc]
    _ ≤ _ := by
      rw [add_mul, mul_assoc a, mul_assoc b, ← hz]
      exact add_le_add (mul_le_mul_of_nonneg_left (optimal p hs _ _ hy) ha)
        (mul_le_mul_of_nonneg_left (optimal p ht _ _ hy) hb)

theorem shrinkage (p : ℕ) {s t : ℝ} (hs : 2 < s) (hst : s < t) :
    kappa p t ≤ (s/t)^(2*p+1) * kappa p s := by
  have hp : 0 < s := by linarith
  have ht := hp.trans hst
  have hm : 0 < s/t := div_pos hp ht
  have hn := (div_lt_one ht).mpr hst
  rw [← add_zero ((s/t)^(2*p+1) * kappa p s), ← zero_mul (kappa p s)]
  apply compare_terms (hs.trans hst) hs hs (by positivity) le_rfl
  intro i j hi hj
  rw [zero_mul, add_zero]
  have hid : pascal t i j = (s/t)^(i+j+1) * pascal s i j := by
    rw [pascal, pascal, div_pow]
    field_simp
  rw [hid]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hm.le hn.le (by omega))
    (pascal_pos hp i j).le

theorem decreasing (p : ℕ) : StrictAntiOn (kappa p) (Set.Ioi 2) := by
  intro s hs t _ hst
  have ht : 0 < t := by have : 2 < s := hs; linarith
  have hp : 0 < s := by have : 2 < s := hs; linarith
  apply lt_of_le_of_lt (shrinkage p hs hst)
  exact mul_lt_of_lt_one_left (kappa_pos p hs)
    (pow_lt_one₀ (div_nonneg hp.le ht.le) ((div_lt_one ht).mpr hst) (by omega))

theorem convex (p : ℕ) : ConvexOn ℝ (Set.Ioi 2) (kappa p) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro s hs t ht a b ha hb hab
  have hr := (convex_Ioi (𝕜 := ℝ) (2:ℝ)) hs ht ha hb hab
  apply compare_terms hr hs ht ha hb
  intro i j _ _
  have hn := (convexOn_zpow (𝕜 := ℝ) (-((i+j+1 : ℕ) : ℤ))).2
    (show s ∈ Set.Ioi 0 from lt_trans (by norm_num : (0:ℝ) < 2) (show 2 < s from hs))
    (show t ∈ Set.Ioi 0 from lt_trans (by norm_num : (0:ℝ) < 2) (show 2 < t from ht)) ha hb hab
  simp only [zpow_neg, zpow_natCast, smul_eq_mul] at hn
  have hm := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) ((i+j).choose i))
  simp only [pascal, div_eq_mul_inv, smul_eq_mul]
  linarith only [hm]

theorem continuous_gap (p : ℕ) : ContinuousOn (kappa p) (Set.Ioi 2) :=
  (convex p).continuousOn isOpen_Ioi

end Mediation.Harmonic
