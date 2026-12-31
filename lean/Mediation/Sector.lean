import Mediation.Mobius

/-! Spectral coordinates of the unrestricted block. The angular sector
with azimuthal index m has k = 2m. Here k can be any natural number. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

/-- Multiplication by a bounded real sequence on the full coefficient space. -/
def multiplier (a : ℕ → ℝ) {M : ℝ} (hm : 0 ≤ M) (h : ∀ i, |a i| ≤ M) :
    Modes →L[ℝ] Modes :=
  let bound (x : Modes) (i : ℕ) : ‖a i * x i‖ ≤ ‖(M • x : Modes) i‖ := by
    change ‖a i * x i‖ ≤ ‖M * x i‖
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs M, abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)
  let L : Modes →ₗ[ℝ] Modes :=
    { toFun := fun x => ⟨fun i => a i * x i, (lp.memℓp (M • x)).mono' (bound x)⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext i
        exact mul_add (a i) (x i) (y i)
      map_smul' := by
        intro r x
        apply lp.ext
        funext i
        exact mul_left_comm (a i) r (x i) }
  L.mkContinuous M fun x => by
    calc
      ‖L x‖ ≤ ‖M • x‖ := lp.norm_mono (by norm_num) (bound x)
      _ = M * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm]

@[simp] theorem mult_apply (a : ℕ → ℝ) {M : ℝ} (hm : 0 ≤ M) (h : ∀ i, |a i| ≤ M)
    (x : Modes) (i : ℕ) : multiplier a hm h x i = a i * x i := rfl

theorem mult_symmetric (a : ℕ → ℝ) {M : ℝ} (hm : 0 ≤ M) (h : ∀ i, |a i| ≤ M)
    (x y : Modes) :
    ⟪x, multiplier a hm h y⟫_ℝ = ⟪multiplier a hm h x, y⟫_ℝ := by
  apply (dot x _).unique
  refine (dot _ y).congr_fun ?_
  intro i
  simp only [mult_apply]
  ring

def value (k : ℕ) (u : Disk) (i : ℕ) : ℝ := u.val ^ (k+1) * (u.val^2)^i

theorem value_bound (k : ℕ) (u : Disk) (i : ℕ) : |value k u i| ≤ 1 := by
  simp only [value, abs_mul, abs_pow]
  refine le_trans (mul_le_of_le_one_right (by positivity) ?_)
    (pow_le_one₀ (abs_nonneg _) u.property.le)
  exact pow_le_one₀ (by positivity) (pow_le_one₀ (abs_nonneg _) u.property.le)

def eigen (k : ℕ) (u : Disk) : Modes →L[ℝ] Modes :=
  multiplier (value k u) zero_le_one (value_bound k u)

def block (k : ℕ) (u : Disk) : Modes →L[ℝ] Modes :=
  let U := (transform k u).toContinuousLinearMap
  U.comp ((eigen k u).comp U)

theorem block_apply (k : ℕ) (u : Disk) (x : Modes) : block k u x =
    transform k u (eigen k u (transform k u x)) := rfl

theorem symmetric (k : ℕ) (u : Disk) (x y : Modes) :
    ⟪block k u x, y⟫_ℝ = ⟪x, block k u y⟫_ℝ := by
  rw [block_apply, block_apply, self_dual, ← self_dual k u x, eigen, mult_symmetric]

theorem diagonalize (k : ℕ) (u : Disk) (x : Modes) (i : ℕ) :
    transform k u (block k u x) i = value k u i * transform k u x i := by
  rw [block_apply, involutive]
  rfl

theorem form (k : ℕ) (u : Disk) (x y : Modes) :
    HasSum (fun i => value k u i * transform k u x i * transform k u y i)
      ⟪block k u x, y⟫_ℝ := by
  rw [← (transform k u).inner_map_map (block k u x) y]
  refine (dot _ _).congr_fun ?_
  intro i
  rw [diagonalize]

theorem nonnegative (k : ℕ) {u : Disk} (hu : 0 ≤ u.val) (x : Modes) :
    0 ≤ ⟪block k u x, x⟫_ℝ := by
  apply (form k u x x).nonneg
  intro i
  rw [mul_assoc, ← sq, value]
  positivity

theorem eigenvector (k : ℕ) (u : Disk) (i : ℕ) :
    block k u (transform k u (e i)) = value k u i • transform k u (e i) := by
  apply (transform k u).injective
  apply lp.ext
  funext j
  rw [diagonalize, involutive, map_smul, involutive]
  change value k u j * e i j = value k u i * e i j
  by_cases h : i = j
  · rw [h]
  · simp [e, lp.single_apply, Pi.single_eq_of_ne (Ne.symm h)]

end Mediation.Harmonic
