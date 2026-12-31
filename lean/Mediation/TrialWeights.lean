import Mediation.TrialScale

/-! Cancellation of the radicals in each azimuthal order. The
Legendre coefficient and the Pascal multiplier use the same weight. -/

noncomputable section
namespace Mediation.Rigid
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

variable {g : Grid}

def rad (g : Grid) (l m : ℕ) := Real.sqrt (R g l m)

theorem rad_nonneg (g : Grid) (l m : ℕ) : 0 ≤ rad g l m := Real.sqrt_nonneg _

theorem rad_sq (g : Grid) (l m : ℕ) : rad g l m ^ 2 = R g l m :=
  Real.sq_sqrt (Nat.cast_nonneg _)

theorem R_cast (g : Grid) (l m : ℕ) :
    (R g l m : ℝ) = (W g m : ℝ) * fac (l-m) * fac (l+m) := by
  simp [R,fac]

theorem W_cast (h : Valid g) (m : ℕ) :
    (W g m : ℝ) = (if m = 0 then 1 else 2) * ((g.d:ℝ)^m)^2 * (1-(tilt g)^2)^m := by
  have hd : 0 < (g.d:ℝ) := by exact_mod_cast h.dpos
  have hr := Nat.pow_le_pow_left h.range 2
  have he : (g.d:ℝ)^2 - (g.a:ℝ)^2 = (g.d:ℝ)^2 * (1-(tilt g)^2) := by
    unfold tilt
    field_simp
  rw [W,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hr,Nat.cast_pow,Nat.cast_pow,he,
    mul_pow,pow_right_comm (g.d:ℝ) 2 m]
  push_cast
  ring

theorem rad_zonal (h : Valid g) {l m : ℕ} (hl : l ≤ g.L) (hm : m ≤ g.M) :
    rad g l m * (Z g l m : ℝ) = (S g : ℝ) * zonalCoeff l m (tilt g) := by
  have hd : 0 < (g.d:ℝ) := by exact_mod_cast h.dpos
  have hf := fac_pos (l+m)
  have ht : 0 ≤ 1 - tilt g ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (angle h).property 2
    rw [sq_abs,one_pow] at hh
    exact sub_nonneg.mpr hh
  have hr := ratio_pos l m
  have h0 : (0:ℝ) < if m = 0 then 1 else 2 := by split <;> norm_num
  have he : rad g l m / ((g.d:ℝ)^m * fac (l+m)) =
      Real.sqrt ((if m = 0 then 1 else 2) * ratio l m * (1-tilt g^2)^m) := by
    apply (sq_eq_sq₀ (div_nonneg (rad_nonneg g l m) (by positivity)) (Real.sqrt_nonneg _)).mp
    rw [div_pow,rad_sq,R_cast,W_cast h,Real.sq_sqrt
      (mul_nonneg (mul_nonneg h0.le hr.le) (pow_nonneg ht _)),ratio]
    field_simp
  rw [Z_cast h hl hm,zonalCoeff,← he]
  ring

theorem rad_pascal (g : Grid) {l m : ℕ} (hm : m ≤ l) :
    azimuth l m * rad g l m = fac l * Real.sqrt (W g m) := by
  have hh := azimuth_pos hm
  have hf := fac_pos l
  have hd := fac_pos (l-m)
  have hp := fac_pos (l+m)
  apply (sq_eq_sq₀ (mul_nonneg hh.le (rad_nonneg g l m))
    (mul_nonneg hf.le (Real.sqrt_nonneg _))).mp
  rw [mul_pow,mul_pow,azimuth_sq hm,rad_sq,R_cast,Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

end Mediation.Rigid
