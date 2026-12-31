import Mediation.AngularFactor
import Mediation.Damping
import Mediation.Rotations

/-! Real azimuthal coordinates are numbered 0,1,2,... with orders
0,1,1,2,2,... . The zonal estimate uses only unit length, its axial
coordinate and orthogonality. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

def order (i : ℕ) := (i+1)/2

def coefficients_at (l : ℕ) (i : ℕ) := azimuth l (order i)

theorem angular_contraction (l : ℕ) : Contracts (coefficients_at l) := by
  intro i
  rw [coefficients_at, abs_of_nonneg (azimuth_nonneg _ _)]
  exact factor_le _ _

def angular (l : ℕ) := damp (angular_contraction l)

theorem angular_at (l : ℕ) (x : Modes) (i : ℕ) :
    angular l x i = azimuth l (order i) * x i := rfl

theorem angular_norm (l : ℕ) (x : Modes) : ‖angular l x‖ ≤ ‖x‖ :=
  damp_norm _ _

theorem after_zero (x : Modes) : HasSum (fun i => x (i+1)^2) (‖x‖^2 - x 0^2) := by
  simpa only [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr (squares x)

theorem angular_loss (l : ℕ) (x : Modes) :
    ‖angular l x‖^2 - x 0^2 ≤ azimuth l 1^2 * (‖x‖^2 - x 0^2) := by
  have hh := after_zero (angular l x)
  rw [angular_at, show order 0 = 0 by rfl, axial_factor, one_mul] at hh
  apply hasSum_le _ hh ((after_zero x).mul_left _)
  intro j
  rw [angular_at, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_left₀ (azimuth_nonneg _ _)
    (factor_anti l (show 1 ≤ order (j+1) by unfold order; omega)) 2

theorem orthogonal_loss {x z : Modes} (hz : ‖z‖ = 1) (hx : ⟪z,x⟫_ℝ = 0) :
    x 0 ^ 2 ≤ (1-z 0^2) * ‖x‖^2 := by
  have he : ⟪e 0 - (z 0) • z,x⟫_ℝ = x 0 := by
    rw [inner_sub_left, real_inner_smul_left, hx, mul_zero, sub_zero, coordinate]
  have hn : ‖e 0 - (z 0) • z‖ ^ 2 = 1 - z 0^2 := by
    rw [norm_sub_sq_real, e_norm, real_inner_smul_right, coordinate, norm_smul,
      hz, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (e 0 - (z 0) • z) x) 2
  rwa [sq_abs, he, mul_pow, hn] at h

def penalty (l : ℕ) (ε : ℝ) : ℝ := Real.sqrt (1 - (1 - azimuth l 1^2) * ε^2)

theorem gap_weight (l : ℕ) : 0 < 1 - azimuth l 1^2 :=
  sub_pos.mpr (pow_lt_one₀ (azimuth_nonneg _ _) (nonaxial _) (by decide))

theorem penalty_lt (l : ℕ) {ε : ℝ} (h : 0 < ε) : penalty l ε < 1 := by
  have ht := mul_pos (gap_weight l) (sq_pos_of_pos h)
  exact (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr (by linarith)

theorem weighted_loss (l : ℕ) {ε : ℝ} (hε : 0 < ε) {x z : Modes}
    (hz : ‖z‖ = 1) (hx : ⟪z,x⟫_ℝ = 0) (h : ε ≤ |z 0|) :
    ‖angular l x‖ ≤ penalty l ε * ‖x‖ := by
  have ht := pow_le_pow_left₀ hε.le h 2
  rw [sq_abs] at ht
  have h0 := orthogonal_loss hz hx
  have h1 := (mul_le_mul_of_nonneg_right ht (sq_nonneg ‖x‖))
  have h2 := mul_le_mul_of_nonneg_left
    (show x 0^2 ≤ (1 - ε^2)*‖x‖^2 by linarith only [h0,h1]) (gap_weight l).le
  have hb (t : ℝ) : t ≤ Real.sqrt t ^ 2 := by rw [Real.sq_sqrt']; exact le_max_left _ _
  have h3 := mul_le_mul_of_nonneg_right
    (hb (1 - (1 - azimuth l 1^2) * ε^2)) (sq_nonneg ‖x‖)
  unfold penalty
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  linarith only [angular_loss l x,h2,h3]

end Mediation.Harmonic
