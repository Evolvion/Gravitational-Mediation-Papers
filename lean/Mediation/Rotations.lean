import Mediation.Geometry
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Paper I, centred rotations. The ambient space may be a whole finite
harmonic truncation. A single pattern must realize both differences.
No irreducibility or continuum approximation is built into these lemmas. -/

noncomputable section
namespace Mediation.Rotations
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def change (U : E →ₗᵢ[ℝ] E) : E →ₗ[ℝ] E := LinearMap.id - U.toLinearMap

def fixed (U : E →ₗᵢ[ℝ] E) : Submodule ℝ E := (change U).ker

theorem mem_fixed (U : E →ₗᵢ[ℝ] E) (x : E) : x ∈ fixed U ↔ U x = x := by
  change x - U x = 0 ↔ U x = x
  rw [sub_eq_zero, eq_comm]

theorem energy (U : E →ₗᵢ[ℝ] E) (x : E) :
    2 * ⟪change U x, x⟫_ℝ = ‖x - U x‖ ^ 2 := by
  change 2 * ⟪x - U x, x⟫_ℝ = _
  rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real,
    U.norm_map, real_inner_comm x (U x)]
  ring

theorem fixed_orthogonal {U : E →ₗᵢ[ℝ] E} {x : E} (hx : U x = x) (y : E) :
    ⟪change U y, x⟫_ℝ = 0 := by
  have h := U.inner_map_map y x
  rw [hx] at h
  change ⟪y - U y, x⟫_ℝ = 0
  rw [inner_sub_left, h, sub_self]

/-- Joint obstruction, still valid in infinite dimension. -/
theorem annihilator (U V : E →ₗᵢ[ℝ] E) :
    (LinearMap.range (change U + change V))ᗮ = fixed U ⊓ fixed V := by
  ext x
  rw [Submodule.mem_orthogonal, Submodule.mem_inf, mem_fixed, mem_fixed]
  constructor
  · intro hx
    have h := hx _ (LinearMap.mem_range_self (change U + change V) x)
    rw [LinearMap.add_apply, inner_add_left] at h
    have hzero : ‖x - U x‖ ^ 2 + ‖x - V x‖ ^ 2 = 0 := by
      linarith only [h, energy U x, energy V x]
    have hu : ‖x - U x‖ = 0 := by nlinarith [sq_nonneg ‖x - V x‖]
    have hv : ‖x - V x‖ = 0 := by nlinarith [sq_nonneg ‖x - U x‖]
    exact ⟨(sub_eq_zero.mp (norm_eq_zero.mp hu)).symm,
      (sub_eq_zero.mp (norm_eq_zero.mp hv)).symm⟩
  · rintro ⟨hu,hv⟩ _ ⟨y,rfl⟩
    rw [LinearMap.add_apply, inner_add_left, fixed_orthogonal hu,
      fixed_orthogonal hv, add_zero]

theorem two_orientations [FiniteDimensional ℝ E] (U : E →ₗᵢ[ℝ] E) :
    LinearMap.range (change U) = (fixed U)ᗮ := by
  have h : (LinearMap.range (change U))ᗮ = fixed U := by
    ext x
    rw [Submodule.mem_orthogonal, mem_fixed]
    constructor
    · intro hx
      have h := hx _ (LinearMap.mem_range_self (change U) x)
      have h0 : ‖x - U x‖ ^ 2 = 0 := by rw [← energy, h, mul_zero]
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))).symm
    · rintro hx _ ⟨y,rfl⟩
      exact fixed_orthogonal hx y
  rw [← h, Submodule.orthogonal_orthogonal]

theorem three_orientations [FiniteDimensional ℝ E] (U V : E →ₗᵢ[ℝ] E) :
    LinearMap.range (change U + change V) = (fixed U ⊓ fixed V)ᗮ := by
  rw [← annihilator, Submodule.orthogonal_orthogonal]

/-- Identity and two rotations of one pattern realize every target exactly
in a finite truncation when their only common fixed vector is zero. -/
theorem one_pattern [FiniteDimensional ℝ E] (U V : E →ₗᵢ[ℝ] E)
    (h : ∀ x, U x = x → V x = x → x = 0) (target : E) :
    ∃ x, x - U x + (x - V x) = target := by
  have hf : fixed U ⊓ fixed V = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact h x ((mem_fixed U x).mp hx.1) ((mem_fixed V x).mp hx.2)
  have he := three_orientations U V
  rw [hf, Submodule.bot_orthogonal_eq_top] at he
  exact LinearMap.range_eq_top.mp he target

/-- Two distinct axes cannot beat the same-axis diagonal optimum.
The admissible set need not be a subspace or a convex set. -/
theorem same_axis (B : E →ₗ[ℝ] E) (symm : ∀ x y, ⟪x, B y⟫_ℝ = ⟪y, B x⟫_ℝ)
    (pos : ∀ x, 0 ≤ ⟪x, B x⟫_ℝ) (A : Set E) (k : ℝ) :
    (∀ x ∈ A, ∀ y ∈ A, |⟪x, B y⟫_ℝ| ≤ k) ↔ (∀ x ∈ A, ⟪x, B x⟫_ℝ ≤ k) := by
  constructor
  · intro h x hx
    exact (le_abs_self _).trans (h x hx x hx)
  · intro h x hx y hy
    have hp := pos (x + y)
    have hm := pos (x - y)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, symm y x] at hp
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, symm y x] at hm
    exact abs_le.mpr ⟨by linarith only [hp,h x hx,h y hy], by linarith only [hm,h x hx,h y hy]⟩

/-- The Legendre recurrence excludes simultaneous cancellation of two
consecutive zonal components at any tilt. -/
theorem consecutive (P : ℕ → ℝ) (z : ℝ) (base : P 0 = 1)
    (recurrence : ∀ n : ℕ, (n + 2 : ℝ) * P (n+2) =
      (2*n+3 : ℝ) * z * P (n+1) - (n+1 : ℝ) * P n) (n : ℕ) :
    P n ≠ 0 ∨ P (n+1) ≠ 0 := by
  induction n with
  | zero => exact Or.inl (by rw [base]; norm_num)
  | succ n ih =>
    by_cases h : P (n+1) = 0
    · right
      intro h'
      have e := recurrence n
      rw [h, h'] at e
      have hn : (n+1 : ℝ) * P n = 0 := by linarith only [e]
      exact (ih.resolve_right (not_not.mpr h)) ((mul_eq_zero.mp hn).resolve_left (by positivity))
    · exact Or.inl h

end Mediation.Rotations
