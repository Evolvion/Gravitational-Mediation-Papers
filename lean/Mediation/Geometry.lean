import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
Quadratic form of four times the partial-transpose Kossakowski matrix of I.
The Hermitian criterion and the adjustable self-term completion concern different
matrices. No statement about physical positivity is taken as an axiom.
-/
noncomputable section
namespace Mediation.Geometry
set_option maxHeartbeats 950000

def form (a b g v x y z w : ℝ) :=
  a*(x^2+y^2) + b*(z^2+w^2) - 2*g*(x*z+y*w) + 2*v*(x*w-y*z)

def PSD (a b g v : ℝ) : Prop := ∀ x y z w, 0 ≤ form a b g v x y z w

theorem form_complex (a b g v x y z w : ℝ) :
    let l : ℂ := ↑x+↑y*Complex.I
    let r : ℂ := ↑z+↑w*Complex.I
    form a b g v x y z w =
      (star l * (↑a*l+(-↑g-↑v*Complex.I)*r) +
       star r * ((-↑g+↑v*Complex.I)*l+↑b*r)).re := by
  simp [form, Complex.mul_re, Complex.mul_im]
  ring

theorem completion (a b g v x y z w : ℝ) :
    a * form a b g v x y z w =
      (a*x-g*z+v*w)^2+(a*y-g*w-v*z)^2+(a*b-g^2-v^2)*(z^2+w^2) := by
  unfold form
  ring

theorem criterion {a b g v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    PSD a b g v ↔ g^2+v^2 ≤ a*b := by
  constructor
  · intro h
    rcases ha.eq_or_lt with h0|h1
    · subst a
      have hbad := h (g*(b+1)) (v*(b+1)) (g^2+v^2) 0
      unfold form at hbad
      by_contra! hpos
      rw [zero_mul] at hpos
      linarith only [hbad, mul_pos (show 0 < b+2 by linarith) (sq_pos_of_pos hpos)]
    · have hq := h g v a 0
      unfold form at hq
      apply le_of_mul_le_mul_left _ h1
      linarith only [hq]
  · intro h x y z w
    rcases ha.eq_or_lt with h0|h1
    · subst a
      rw [zero_mul] at h
      have hg : g=0 := by nlinarith [sq_nonneg v]
      have hv : v=0 := by nlinarith [sq_nonneg g]
      rw [hg,hv]
      simp only [form, zero_mul, mul_zero, zero_add, sub_zero, add_zero]
      positivity
    · apply nonneg_of_mul_nonneg_right _ h1
      rw [completion]
      have : 0 ≤ a*b-g^2-v^2 := by linarith
      positivity

/-- An explicit negative direction whenever the test fails at positive a. -/
theorem negative {a b g v : ℝ} (ha : 0 < a) (h : a*b < g^2+v^2) :
    form a b g v g v a 0 < 0 := by
  unfold form
  linarith only [mul_lt_mul_of_pos_left h ha]

theorem dp {a b g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    PSD a b g (-g) ↔ 2*g^2 ≤ a*b := by
  rw [criterion ha hb]
  ring_nf

theorem normalized_dp {a b g k : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hk : g^2 = k^2*(a*b)) :
    PSD a b g (-g) ↔ k^2 ≤ 1/2 := by
  rw [dp ha.le hb.le, hk]
  constructor
  · intro h
    apply le_of_mul_le_mul_right _ (mul_pos ha hb)
    linarith only [h]
  · intro h
    linarith only [mul_le_mul_of_nonneg_right h (mul_pos ha hb).le]

/-- Positivity of both real completions forces the product condition even if
the two diagonal shifts are completely free. -/
theorem product_necessary {a b g v c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : PSD (a+c) (b+d) (g+v) 0)
    (hm : PSD (a-c) (b-d) (g-v) 0) : v^2 ≤ a*b := by
  have hh : PSD a b v 0 := by
    intro x y z w
    have h1 := hp x y z w
    have h2 := hm x y (-z) (-w)
    unfold form at *
    linarith only [h1,h2]
  simpa using (criterion ha hb).mp hh

theorem shifted {a b g v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg : g^2 ≤ a*b) (hv : v^2 ≤ a*b) :
    PSD (a+v*g/b) (b+v*g/a) (g+v) 0 := by
  have he : -(a*b) ≤ v*g := by nlinarith [sq_nonneg (v+g)]
  have h1 : 0 ≤ a+v*g/b := by
    rw [add_comm, ← neg_le_iff_add_nonneg, le_div_iff₀ hb]
    linarith only [he]
  have h2 : 0 ≤ b+v*g/a := by
    rw [add_comm, ← neg_le_iff_add_nonneg, le_div_iff₀ ha]
    linarith only [he]
  rw [criterion h1 h2]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr hv)]

/-- Exactly the freedom needed for the Gaussian completion in the report. -/
theorem product_iff {a b g v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : g^2 ≤ a*b) :
    (∃ c d : ℝ, PSD (a+c) (b+d) (g+v) 0 ∧ PSD (a-c) (b-d) (g-v) 0) ↔
      v^2 ≤ a*b := by
  constructor
  · rintro ⟨_,_,p,m⟩
    exact product_necessary ha hb p m
  · intro hv
    by_cases h : a*b=0
    · have h0 : v=0 := by nlinarith
      have h1 : PSD a b g 0 := (criterion ha hb).mpr (by simpa using hg)
      exact ⟨0,0,by simpa [h0] using h1,by simpa [h0] using h1⟩
    have pa := lt_of_le_of_ne ha (Ne.symm (left_ne_zero_of_mul h))
    have pb := lt_of_le_of_ne hb (Ne.symm (right_ne_zero_of_mul h))
    refine ⟨v*g/b, v*g/a, shifted pa pb hg hv, ?_⟩
    simpa [sub_eq_add_neg, neg_div] using
      (shifted pa pb hg (show (-v)^2 ≤ a*b by simpa using hv))

end Mediation.Geometry
