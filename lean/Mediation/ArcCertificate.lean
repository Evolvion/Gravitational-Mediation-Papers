import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Paper I, all-axis upper certificates. The algebraic argument needs only
nonnegativity on the kernel of one functional, even in infinite dimension.
The interpolation estimate applies to a single sign or to their sum. -/

noncomputable section
namespace Mediation.Arc
open Set

/-- One negative vector excludes negativity on its form-orthogonal complement. -/
theorem one_negative {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (L : E →ₗ[ℝ] ℝ)
    (index : ∀ y, L y = 0 → 0 ≤ B y y) {w x : E}
    (neg : B w w < 0) (left : B w x = 0) (right : B x w = 0) : 0 ≤ B x x := by
  have hw : L w ≠ 0 := fun h => (index w h).not_gt neg
  have h := index ((L w) • x - (L x) • w) (by simp [mul_comm])
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, left, right, mul_zero, sub_zero, zero_sub] at h
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero hw)
  nlinarith only [h, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (L x)) neg.le]

/-- Add a quadratic to turn the lower bound on the second derivative into convexity. -/
theorem corrected {a b M : ℝ} {f d e : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x)
    (he : ∀ x ∈ Ioo a b, HasDerivAt d (e x) x)
    (lo : ∀ x ∈ Ioo a b, -40*M ≤ e x) :
    ConvexOn ℝ (Icc a b) (fun x => f x + 20*M*x^2) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b)
    (f' := fun x => d x + 40*M*x) (f'' := fun x => e x + 40*M)
  · exact hf.add (by fun_prop)
  · intro x hx
    rw [interior_Icc] at hx
    have h : HasDerivAt (fun y : ℝ => 20*M*y^2) (40*M*x) x := by
      convert ((hasDerivAt_id' x).pow 2).const_mul (20*M) using 1
      ring
    exact ((hd x hx).add h).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have h : HasDerivAt (fun y : ℝ => 40*M*y) (40*M) x := by
      simpa using (hasDerivAt_id' x).const_mul (40*M)
    exact ((he x hx).add h).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    linarith only [lo x hx]

/-- An interval of angular width at most 2H costs at most 20 M H². -/
theorem interpolation {a b M H C : ℝ} {f : ℝ → ℝ} (m : 0 ≤ M)
    (width : b-a ≤ 2*H) (convex : ConvexOn ℝ (Icc a b) (fun x => f x + 20*M*x^2))
    (fa : f a ≤ C) (fb : f b ≤ C) {x : ℝ} (hx : x ∈ Icc a b) :
    f x ≤ C + 20*M*H^2 := by
  rcases (hx.1.trans hx.2).eq_or_lt with h | h
  · have eq := le_antisymm hx.1 (hx.2.trans_eq h.symm)
    rw [← eq]
    exact fa.trans (le_add_of_nonneg_right (by positivity))
  let t := (x-a)/(b-a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr h.le)
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one (sub_pos.mpr h)).mpr
    (by linarith only [hx.2]))
  have split : (1-t)*a+t*b = x := by
    have hba := sub_pos.mpr h
    unfold t
    field_simp
    ring
  have chord := convex.2 (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) ht' ht
    (by ring)
  simp only [smul_eq_mul, split] at chord
  have spread : (1-t)*t*(b-a)^2 ≤ H^2 := by
    calc
      _ ≤ (1/4:ℝ)*(2*H)^2 := mul_le_mul
        (by nlinarith [sq_nonneg (t-1/2)]) (pow_le_pow_left₀ (sub_nonneg.mpr h.le) width 2)
        (sq_nonneg _) (by norm_num)
      _ = _ := by ring
  have sq : (1-t)*a^2 + t*b^2 = x^2 + (1-t)*t*(b-a)^2 := by
    conv_rhs => lhs; rw [← split]
    ring
  have hm : 0 ≤ 20*M := by positivity
  linarith only [chord, mul_le_mul_of_nonneg_left fa ht', mul_le_mul_of_nonneg_left fb ht,
    congrArg (fun z => 20*M*z) sq, mul_le_mul_of_nonneg_left spread hm]

/-- A strictly negative upper certificate at both endpoints survives both rounding
and interpolation throughout the entire angular interval. -/
theorem accepted {a b M H A B err : ℝ} {f d e : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x)
    (he : ∀ x ∈ Ioo a b, HasDerivAt d (e x) x)
    (lo : ∀ x ∈ Ioo a b, -40*M ≤ e x) (m : 0 ≤ M) (width : b-a ≤ 2*H)
    (fa : f a ≤ A + err) (fb : f b ≤ B + err)
    (test : max A B + err + 20*M*H^2 < 0) {x : ℝ} (hx : x ∈ Icc a b) :
    f x < 0 :=
  lt_of_le_of_lt (interpolation m width (corrected hf hd he lo)
    (fa.trans (add_le_add_left (le_max_left A B) err))
    (fb.trans (add_le_add_left (le_max_right A B) err)) hx) test

end Mediation.Arc
