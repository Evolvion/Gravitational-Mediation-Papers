import Mediation.Hardy

/-! The weighted Möbius map of Paper I acts isometrically on each real
harmonic sector. The identity on reproducing vectors is proved first
and extended by density. No Hardy-space diagonalization is presumed. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

theorem disk_sq (t : Disk) : 0 < 1 - t.val ^ 2 := by
  obtain ⟨hl,hu⟩ := abs_lt.mp t.property
  nlinarith only [hl,hu]

theorem denom (s t : Disk) : 0 < 1-s.val*t.val :=
  sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) (mul_lt s t))

def swap (u t : Disk) : Disk :=
  ⟨(u.val - t.val) / (1 - u.val*t.val), by
    have hu := abs_lt.mp u.property
    have ht := abs_lt.mp t.property
    rw [abs_lt, lt_div_iff₀ (denom u t), div_lt_iff₀ (denom u t)]
    constructor
    · nlinarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hu.1)]
    · nlinarith only [mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr hu.2)]⟩

def prefactor (u t : Disk) : ℝ := Real.sqrt (1-u.val^2)/(1-u.val*t.val)

theorem prefactor_pos (u t : Disk) : 0 < prefactor u t :=
  div_pos (Real.sqrt_pos.mpr (disk_sq u)) (denom u t)

theorem swap_twice (u t : Disk) : swap u (swap u t) = t := by
  apply Subtype.ext
  apply (div_eq_iff (denom u (swap u t)).ne').mpr
  change u.val - (u.val - t.val) / (1-u.val*t.val) =
    t.val * (1-u.val*((u.val - t.val) / (1-u.val*t.val)))
  have ht := denom u t
  field_simp
  ring

theorem prefactor_square (u : Disk) : Real.sqrt (1-u.val^2)^2 = 1-u.val^2 :=
  Real.sq_sqrt (disk_sq u).le

theorem unit_factor (u t : Disk) : prefactor u t * prefactor u (swap u t) = 1 := by
  unfold prefactor
  have ht := denom u t
  have hs := denom u (swap u t)
  field_simp
  rw [prefactor_square]
  change 1 - u.val^2 = (1-u.val*t.val)*(1 - u.val*((u.val-t.val)/(1-u.val*t.val)))
  field_simp
  ring

theorem covariant (u s t : Disk) :
    prefactor u s * prefactor u t * (1-s.val*t.val) =
      1 - (swap u s).val * (swap u t).val := by
  have hs := denom u s
  have ht := denom u t
  simp only [prefactor,swap]
  field_simp
  rw [prefactor_square]
  ring

theorem involution_exists (k : ℕ) (u : Disk) :
    ∃ U : Modes →ₗᵢ[ℝ] Modes, ∀ t, U (kernel k t) =
      prefactor u t ^ (k+1) • kernel k (swap u t) := by
  apply gram_extension
  intro s t
  rw [real_inner_smul_left, real_inner_smul_right, pairing, pairing,
    ← mul_assoc, ← mul_pow, ← covariant, mul_pow]
  have p := mul_pos (prefactor_pos u s) (prefactor_pos u t)
  have q := denom s t
  field_simp
  simp only [mul_pow]

def transform (k : ℕ) (u : Disk) : Modes →ₗᵢ[ℝ] Modes := (involution_exists k u).choose

theorem action (k : ℕ) (u t : Disk) :
    transform k u (kernel k t) = prefactor u t ^ (k+1) • kernel k (swap u t) :=
  (involution_exists k u).choose_spec t

theorem involutive (k : ℕ) (u : Disk) (x : Modes) :
    transform k u (transform k u x) = x := by
  let L := (transform k u).toContinuousLinearMap
  refine on_kernels k (L.comp L) (ContinuousLinearMap.id ℝ Modes) ?_ x
  intro t
  change transform k u (transform k u (kernel k t)) = kernel k t
  rw [action, map_smul, action, swap_twice, smul_smul, ← mul_pow, unit_factor, one_pow, one_smul]

theorem self_dual (k : ℕ) (u : Disk) (x y : Modes) :
    ⟪transform k u x, y⟫_ℝ = ⟪x, transform k u y⟫_ℝ := by
  have h := (transform k u).inner_map_map x (transform k u y)
  rw [involutive] at h
  exact h

end Mediation.Harmonic
