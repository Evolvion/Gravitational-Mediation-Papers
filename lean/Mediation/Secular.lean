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
After eliminating the zeroth diagonal coordinate in I, test whether the quadratic
form has a positive direction. This is a genuine infinite-sum statement. The
diagonalization, the values of the moment sums and their convergence are inputs.
-/
noncomputable section
namespace Mediation.Secular
set_option maxHeartbeats 850000
variable {ι : Type*}

def boundedForm (w c p : ι → ℝ) (g : ℝ) : Prop :=
  ∀ (x : ι → ℝ) (E C : ℝ), HasSum (fun i => w i*(x i)^2) E →
    HasSum (fun i => c i*x i) C → HasSum (fun i => p i*x i) 0 → g*C^2 ≤ E

theorem projection {w c p : ι → ℝ} {g T₀ T₁ T₂ d : ℝ} (hw : ∀ i, 0 < w i)
    (hg : 0 ≤ g)
    (h₀ : HasSum (fun i => (c i)^2/w i) T₀)
    (h₁ : HasSum (fun i => p i*c i/w i) T₁)
    (h₂ : HasSum (fun i => (p i)^2/w i) T₂)
    (hd : d*T₂=T₁) :
    boundedForm w c p g ↔ g*(T₀-d*T₁) ≤ 1 := by
  let y (i : ι) := (c i-d*p i)/w i
  have hp : HasSum (fun i => p i*y i) 0 := by
    have h := h₁.sub (h₂.mul_left d)
    rw [hd, sub_self] at h
    apply h.congr_fun
    intro i
    dsimp [y]
    ring
  have hc : HasSum (fun i => c i*y i) (T₀-d*T₁) := by
    apply (h₀.sub (h₁.mul_left d)).congr_fun
    intro i
    dsimp [y]
    ring
  have he : HasSum (fun i => w i*y i^2) (T₀-d*T₁) := by
    have h := hc.sub (hp.mul_left d)
    rw [mul_zero,sub_zero] at h
    apply h.congr_fun
    intro i
    have := hw i
    dsimp [y]
    field_simp
  constructor
  · intro test
    have h := test y _ _ he hc hp
    have hn := he.nonneg (fun i => mul_nonneg (hw i).le (sq_nonneg _))
    rcases hn.eq_or_lt with hz | hz
    · simp [← hz]
    · apply le_of_mul_le_mul_right _ hz
      linarith only [h]
  · intro h x E C hE hC hP
    have hcross : HasSum (fun i => w i*y i*x i) C := by
      have hh := hC.sub (hP.mul_left d)
      rw [mul_zero,sub_zero] at hh
      apply hh.congr_fun
      intro i
      have := hw i
      dsimp [y]
      field_simp
    have hs := ((he.mul_left ((g*C)^2)).sub (hcross.mul_left (2*g*C))).add hE
    have hn := hs.nonneg (by
      intro i
      linarith only [mul_nonneg (hw i).le (sq_nonneg (g*C*y i-x i))])
    linarith only [hn, mul_le_mul_of_nonneg_right h (mul_nonneg hg (sq_nonneg C))]

theorem fixed_mass {w c : ι → ℝ} {g T₀ : ℝ} (hw : ∀ i, 0 < w i)
    (hg : 0 ≤ g) (h₀ : HasSum (fun i => (c i)^2/w i) T₀) :
    boundedForm w c (fun _ => 0) g ↔ g*T₀ ≤ 1 := by
  have h := projection (p := fun _ => 0) (T₁ := 0) (T₂ := 0) (d := 0)
    hw hg h₀ (by simp) (by simp) (by simp)
  simpa using h

theorem fixed_moment {w c p : ι → ℝ} {g T₀ T₁ T₂ : ℝ} (hw : ∀ i, 0 < w i)
    (hg : 0 ≤ g)
    (h₀ : HasSum (fun i => (c i)^2/w i) T₀)
    (h₁ : HasSum (fun i => p i*c i/w i) T₁)
    (h₂ : HasSum (fun i => (p i)^2/w i) T₂)
    (ht : 0 < T₂) :
    boundedForm w c p g ↔ g*(T₀-T₁^2/T₂) ≤ 1 := by
  rw [projection hw hg h₀ h₁ h₂ (div_mul_cancel₀ T₁ ht.ne')]
  ring_nf

/-- Finite weighted Schur bound for a symmetric, nonnegative compression. -/
theorem schur (s : Finset ι) (K : ι → ι → ℝ) (w x : ι → ℝ) (t : ℝ)
    (hw : ∀ i ∈ s, 0 < w i)
    (hs : ∀ i ∈ s, ∀ j ∈ s, K i j = K j i)
    (hp : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j)
    (hr : ∀ i ∈ s, ∑ j ∈ s, K i j*w j ≤ t*w i) :
    ∑ i ∈ s, ∑ j ∈ s, K i j*x i*x j ≤ t*∑ i ∈ s, (x i)^2 := by
  let A (i j : ι) := K i j*w j*((x i)^2/w i)
  have he : ∑ i ∈ s, ∑ j ∈ s, A i j ≤ t*∑ i ∈ s, x i^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h := hw i hi
    dsimp [A]
    rw [← Finset.sum_mul]
    apply (mul_le_mul_of_nonneg_right (hr i hi)
      (show 0 ≤ (x i)^2/w i by positivity)).trans_eq
    field_simp
  have hq : 2*(∑ i ∈ s, ∑ j ∈ s, K i j*x i*x j) ≤
      ∑ i ∈ s, ∑ j ∈ s, (A i j + A j i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    dsimp [A]
    have h1 := hw i hi
    have h2 := hw j hj
    rw [← hs i hi j hj]
    field_simp
    linarith only [mul_nonneg (hp i hi j hj)
      (sq_nonneg (w j*x i-w i*x j))]
  simp only [Finset.sum_add_distrib] at hq
  have hsym : ∑ i ∈ s, ∑ j ∈ s, A j i = ∑ i ∈ s, ∑ j ∈ s, A i j :=
    Finset.sum_comm
  linarith only [he,hq,hsym]

end Mediation.Secular
