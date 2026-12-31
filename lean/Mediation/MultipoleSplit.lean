import Mediation.OrientationThreshold

/-! Separating the axial part of a pattern from all nonaxial
coordinates. The latter have a common bound given by order one. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

def longitudinal (X : Pattern) : Pattern := fun l => X l 0 • e 0
def transverse (X : Pattern) := X - longitudinal X

theorem single_mode (l n : ℕ) :
    angular l (e n) = azimuth l (order n) • e n := by
  apply lp.ext
  funext j
  rw [angular_at,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases h : j = n
  · rw [h]
  · simp [e,lp.single_apply,h]

@[simp] theorem axial_image (l : ℕ) : angular l (e 0) = e 0 := by
  rw [single_mode, show order 0 = 0 by rfl, axial_factor, one_smul]

@[simp] theorem axial_coordinate (l : ℕ) (x : Modes) : angular l x 0 = x 0 := by
  rw [angular_at,show order 0 = 0 by rfl,axial_factor,one_mul]

@[simp] theorem transverse_zero (X : Pattern) (l : ℕ) : transverse X l 0 = 0 := by
  change (X l - X l 0 • e 0 : Modes) 0 = 0
  rw [← coordinate,inner_sub_right,coordinate,real_inner_smul_right,
    real_inner_self_eq_norm_sq,e_norm]
  ring

theorem transverse_size (X : Pattern) (l : ℕ) : ‖transverse X l‖^2 = ‖X l‖^2 - X l 0^2 := by
  change ‖X l - X l 0 • e 0‖^2 = _
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm,coordinate,
    norm_smul,e_norm,Real.norm_eq_abs,mul_one,sq_abs]
  ring

theorem transverse_support {p : ℕ} {T : Finset ℕ} {X : Pattern} (hx : admissible p T X) :
    allowed p T (fun i => ‖transverse X i‖) := by
  intro i hi hp
  simp [transverse,longitudinal,hx.1 _ hi hp]

theorem scalar_row (s : ℝ) (T : Finset ℕ) (X : Pattern) (y : ℕ → ℝ) :
    interaction s T X (fun j => y j • e 0) =
      ∑ i ∈ T, ∑ j ∈ T, pascal s i j * X i 0 * y j := by
  unfold interaction
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,axial_image,real_inner_smul_right,real_inner_comm,coordinate,axial_coordinate]
  ring

theorem scalar_value (s : ℝ) (T : Finset ℕ) (X : Pattern) :
    interaction s T X (longitudinal X) = energy s T (fun i => X i 0) :=
  scalar_row s T X _

theorem split_value (s : ℝ) (T : Finset ℕ) (X : Pattern) :
    interaction s T X X =
      energy s T (fun i => X i 0) + interaction s T (transverse X) (transverse X) := by
  have hh : interaction s T (transverse X) (longitudinal X) = 0 := by
    unfold longitudinal
    rw [scalar_row]
    simp
  have h : interaction s T X (transverse X) = interaction s T (transverse X) (transverse X) := by
    rw [interaction_comm]
    conv => rhs; arg 4; unfold transverse
    rw [interaction_sub, hh, sub_zero]
  rw [← h, ← scalar_value]
  conv => rhs; arg 2; arg 4; unfold transverse
  rw [interaction_sub,add_sub_cancel]

def dipole (i : ℕ) := azimuth i 1

theorem dipole_contracts : Contracts dipole := by
  intro i
  rw [dipole,abs_of_nonneg (azimuth_nonneg _ _)]
  exact factor_le _ _

def dipoleNorm (p : ℕ) (u : Disk) := ‖damped p u dipole_contracts‖

theorem transverse_bound {p : ℕ} {s : ℝ} (hs : 2 < s) {T : Finset ℕ} {X : Pattern}
    (hx : admissible p T X) : interaction s T (transverse X) (transverse X) ≤
      dipoleNorm p (radius hs) * amplitude T (transverse X) := by
  apply le_trans _ (finite_damped hs dipole_contracts (transverse_support hx))
  apply envelope hs
  intro i _
  have h := angular_loss i (transverse X i)
  rw [transverse_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,sub_zero] at h
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (azimuth_nonneg i 1) (norm_nonneg _))).mp
  rw [mul_pow]
  exact h

end Mediation.Harmonic
