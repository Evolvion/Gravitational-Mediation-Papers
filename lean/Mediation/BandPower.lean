import Mediation.BandTaylor

/-! A logarithmic integer powering scheme with a uniform accumulated
absolute error. No division in this recurrence is exact by assumption. -/

noncomputable section
namespace Mediation.Band
open Mediation.Cell Mediation.Planes
open Real

variable {x : ℝ} {a : ℕ}

theorem unit_product {x y l r u v : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hx : x ≤ 1) (hy : y ≤ 1)
    (h₁ : l ≤ x ∧ x ≤ l+u) (h₂ : r ≤ y ∧ y ≤ r+v) :
    l*r ≤ x*y ∧ x*y ≤ l*r + (u+v) := by
  refine ⟨mul_le_mul h₁.1 h₂.1 hr (hl.trans h₁.1),?_⟩
  linarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr h₁.1) (sub_nonneg.mpr hy),
    mul_nonneg (sub_nonneg.mpr h₂.1) (sub_nonneg.mpr (h₁.1.trans hx))]

theorem fraction_nonneg (a : ℕ) : 0 ≤ fraction a := by
  unfold fraction
  positivity

theorem floor_bounds (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b:ℕ):ℝ) + 1 := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  refine ⟨Nat.cast_div_le,(div_le_iff₀ hp).mpr ?_⟩
  rw [mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le

theorem floor_fraction (a : ℕ) {b : ℕ} (hb : 0 < b) :
    fraction (a/b) ≤ fraction a/b ∧ fraction a/b ≤ fraction (a/b) + 1/P := by
  have h := floor_bounds a hb
  unfold fraction
  rw [div_right_comm, ← add_div]
  exact ⟨div_le_div_of_nonneg_right h.1 Ppos.le, div_le_div_of_nonneg_right h.2 Ppos.le⟩

theorem raise_bounds (hx : 0 ≤ x) (hu : x ≤ 1)
    (ha : fraction a ≤ x ∧ x ≤ fraction a + 3/P) (n i : ℕ) (hi : i < 2^n) :
    fraction (raise a n i) ≤ x^i ∧ x^i ≤ fraction (raise a n i) + (2^n-1)*(4/P) := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by norm_num at hi;omega
    norm_num [this,raise,fraction,P]
  | succ n ih =>
    rw [pow_succ] at hi
    have hh := ih (i/2) (by omega)
    let k := raise a n (i/2)
    have h0 := fraction_nonneg k
    have h1 := pow_le_one₀ hx hu (n := i/2)
    have h2 := unit_product h0 h0 h1 h1 hh hh
    have hp : 0 < P := by norm_num [P]
    rw [raise]
    split
    · have eq : x^i = x^(i/2)*x^(i/2) := by rw [← pow_add]; congr 1; omega
      have h3 := floor_fraction (k*k) hp
      rw [show fraction (k*k)/P = fraction k*fraction k by
        unfold fraction; rw [Nat.cast_mul]; ring] at h3
      rw [eq,pow_succ]
      change fraction (k*k/P) ≤ _ ∧ _ ≤ fraction (k*k/P) + _
      simp only [div_eq_mul_inv] at h2 h3 ⊢
      constructor <;> linarith only [h2,h3,inv_nonneg.mpr Ppos.le]
    · have eq : x^i = x^(i/2)*x^(i/2)*x := by rw [← pow_add,← pow_succ]; congr 1; omega
      have h3 := unit_product (mul_nonneg h0 h0) (fraction_nonneg a)
        ((mul_le_mul_of_nonneg_right h1 (pow_nonneg hx _)).trans (by rw [one_mul]; exact h1)) hu h2 ha
      have h4 := floor_fraction (k*k*a) (Nat.mul_pos hp hp)
      rw [show fraction (k*k*a)/((P*P:ℕ):ℝ) = fraction k*fraction k*fraction a by
        unfold fraction; push_cast; ring] at h4
      rw [eq,pow_succ]
      change fraction (k*k*a/(P*P)) ≤ _ ∧ _ ≤ fraction (k*k*a/(P*P)) + _
      simp only [div_eq_mul_inv] at h3 h4 ⊢
      constructor <;> linarith only [h3,h4]

end Mediation.Band
