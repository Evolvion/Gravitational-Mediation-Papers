import Mediation.PascalNorm

/-! Strict positivity and simplicity. The proof compares each row
with its value on the coordinatewise absolute value, then uses equality
in the norm bound. It also supplies a rigidity statement for equality. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

def magnitude (x : Modes) : Modes := ⟨fun i => |x i|, of_squares (by
  simp only [sq_abs]
  exact (squares x).summable)⟩

@[simp] theorem mag_at (x : Modes) (i : ℕ) : magnitude x i = |x i| := rfl

@[simp] theorem mag_norm (x : Modes) : ‖magnitude x‖ = ‖x‖ := by
  have h := squares (magnitude x)
  simp only [mag_at, sq_abs] at h
  nlinarith [h.unique (squares x), norm_nonneg x, norm_nonneg (magnitude x)]

theorem modes_ne {x : Modes} (hx : x ≠ 0) : ∃ n, x n ≠ 0 := by
  by_contra! h
  exact hx (lp.ext (funext h))

theorem axial_row {s : ℝ} (hs : 2 < s) (x : Modes) (i : ℕ) :
    HasSum (fun j => pascal s i j * x j) (block 0 (radius hs) x i) := by
  rw [← coordinate, ← symmetric]
  apply (dot _ _).congr_fun
  intro j
  rw [axial (u := radius hs) (root_pos hs), inverse]

theorem row_majorant {s : ℝ} (hs : 2 < s) (x : Modes) (i : ℕ) :
    |block 0 (radius hs) x i| ≤ block 0 (radius hs) (magnitude x) i := by
  have hp (j : ℕ) : 0 < pascal s i j := pascal_pos (by linarith) _ _
  apply abs_le.mpr
  constructor
  · rw [neg_le]
    apply hasSum_le _ (axial_row hs x i).neg (axial_row hs (magnitude x) i)
    intro j
    rw [← mul_neg, mag_at]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) (hp j).le
  · apply hasSum_le _ (axial_row hs x i) (axial_row hs (magnitude x) i)
    exact fun j => mul_le_mul_of_nonneg_left (le_abs_self _) (hp j).le

theorem absolute_bound {s : ℝ} (hs : 2 < s) (x y : Modes) :
    ⟪block 0 (radius hs) x,y⟫_ℝ ≤ ⟪block 0 (radius hs) (magnitude x),magnitude y⟫_ℝ := by
  apply hasSum_le _ (dot _ _) (dot _ _)
  intro j
  apply (le_abs_self _).trans
  rw [abs_mul, mag_at]
  exact mul_le_mul_of_nonneg_right (row_majorant hs x _) (abs_nonneg _)

theorem maximal_eq {A : Modes →L[ℝ] Modes} {x : Modes}
    (h : ‖A‖ * ‖x‖ ^ 2 ≤ ⟪A x,x⟫_ℝ) : A x = ‖A‖ • x := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have h' := norm_sub_sq_real (A x) (‖A‖ • x)
  rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg A)] at h'
  have ha := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm x) 2
  nlinarith only [h',ha,mul_le_mul_of_nonneg_left h (norm_nonneg A),
    sq_nonneg ‖A x - ‖A‖ • x‖]

theorem top_vanishes {p : ℕ} {s : ℝ} (hs : 2 < s) {x : Modes}
    (h : compressed p (radius hs) x = kappa p s • x) : vanishes p x := by
  intro n hn
  have hx : vanishes p (compressed p (radius hs) x) := cutoff_vanishes _ _
  have hf := hx n hn
  rw [h, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hf
  exact (mul_eq_zero.mp hf).resolve_left (kappa_pos p hs).ne'

theorem top_magnitude {p : ℕ} {s : ℝ} (hs : 2 < s) {x : Modes}
    (h : compressed p (radius hs) x = kappa p s • x) :
    compressed p (radius hs) (magnitude x) = kappa p s • magnitude x := by
  have hx := top_vanishes hs h
  have hm : vanishes p (magnitude x) := fun i hi => by rw [mag_at, hx i hi, abs_zero]
  have hi := congrArg (fun y => ⟪y,x⟫_ℝ) h
  simp only [compressed_form, cutoff_fixed hx, real_inner_smul_left, real_inner_self_eq_norm_sq] at hi
  rw [← pascal_norm p hs]
  apply maximal_eq
  rw [compressed_form, cutoff_fixed hm, mag_norm, pascal_norm, ← hi]
  exact absolute_bound hs x x

theorem top_ne_zero {p : ℕ} {s : ℝ} (hs : 2 < s) {x : Modes} (hx : x ≠ 0)
    (h : compressed p (radius hs) x = kappa p s • x) {i : ℕ} (hi : p ≤ i) :
    x i ≠ 0 := by
  obtain ⟨j,hj⟩ := modes_ne hx
  have hh := top_magnitude hs h
  have hp := (mul_pos (pascal_pos (by linarith : 0 < s) i j) (abs_pos.mpr hj)).trans_le
    (le_hasSum (axial_row hs (magnitude x) i) j
      (fun n _ => mul_nonneg (pascal_pos (by linarith) i n).le (abs_nonneg _)))
  have he := congrArg (fun v : Modes => v i) hh
  simp only [compressed, ContinuousLinearMap.comp_apply, cutoff_fixed (top_vanishes hs hh),
    cutoff_at, ite_eq_right (not_lt.mpr hi), lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, mag_at] at he
  intro hz
  rw [he, hz, abs_zero, mul_zero] at hp
  exact lt_irrefl _ hp

theorem simple {p : ℕ} {s : ℝ} (hs : 2 < s) {x y : Modes} (hx : x ≠ 0)
    (h : compressed p (radius hs) x = kappa p s • x)
    (g : compressed p (radius hs) y = kappa p s • y) :
    ∃ c : ℝ, y = c • x := by
  let c := y p / x p
  refine ⟨c,sub_eq_zero.mp ?_⟩
  by_contra hne
  have he : compressed p (radius hs) (y - c • x) = kappa p s • (y - c • x) := by
    rw [map_sub, map_smul, g, h, smul_sub, smul_comm c]
  apply top_ne_zero hs hne he (le_refl p)
  rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (top_ne_zero hs hx h (le_refl p))).symm

end Mediation.Harmonic
