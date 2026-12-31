import Mediation.RidgeRaw
import Mediation.RidgeSensor

/-! Paper II, Fourier-grid threshold. The register has four signal
modes and a finite Fourier tag. The proof gives existence of a finite
tag size, without assuming the manuscript's quantitative resolution
estimate or an oracle for trace norms. -/

noncomputable section
namespace Mediation.Ridge
open scoped Matrix ComplexOrder ComplexConjugate Topology
open Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000

open Real Filter

variable {n : ℕ}

def gridY (K : ℝ) (i : Paths n) :=
  2*π*(((i.1:ℕ):ℝ) + ((i.2:ℕ):ℝ)/4)/K

theorem grid_phase {K : ℝ} (hk : K ≠ 0) (t : ℝ) (i : Paths n) :
    rot (K*gridY K i) t = circle t^(i.1:ℕ) * circle (t/4)^(i.2:ℕ) := by
  rw [gridY,mul_div_cancel₀ _ hk,circle_pow,circle_pow,← circle_add,rot,circle]
  congr 1
  push_cast
  ring

theorem grid_state {K : ℝ} (hk : K ≠ 0) (n : ℕ) (t : ℝ) :
    wave K (gridY K) (state n 0) t = state n t := by
  funext i
  rw [wave,grid_phase hk]
  simp only [state,tensor,chip,tag,zero_div,circle_zero,one_pow]
  ring

/-- At the endpoint itself, every positive C admits an actual finite
run. The first two measurements are Z and X. Bob uses a single
projective measurement for each of the two settings. -/
theorem finite_grid {C : ℝ} (hc : 0<C) :
    ∃ (J : ℕ) (r : Run), 0 < J ∧ r.m = 2 ∧ r.n = 4*J ∧
      2 < score r C (0.14798844/C) := by
  let K := √(2*C*h)
  have hk : K^2 = 2*C*h := Real.sq_sqrt (by unfold h; positivity)
  have h₀ : K ≠ 0 := by unfold K h; positivity
  obtain ⟨k,hw⟩ := sensor_win (K^2)
  have h₁ := state_unit (Nat.succ_pos k) 0
  have h₂ := meter_sharp (Nat.succ_pos k) (sensor_sharp (K^2))
  have he : 0 < ∫ t, g t * pay (K^2) t
      (wave K (gridY K) (state (k+1) 0) t) (wave K (gridY K) (state (k+1) 0) (t+1))
      (meter (k+1) (sensor (K^2))) := by
    simp_rw [grid_state h₀]
    exact hw
  obtain ⟨r,hm,hn,hs⟩ := realize hc hk (gridY K) _ _ h₁ h₂ he
  refine ⟨k+1,r,Nat.succ_pos k,hm,?_,hs⟩
  rw [hn]
  simp [Paths,Four,mul_comm]

/-- Every smaller squared mismatch wins by adding local dephasing.
The upper domain of the parameter is independent of C. -/
theorem fourier_win {C a : ℝ} (hc : 0<C) (ha : a ≤ 0.14798844) : Wins C (a/C) := by
  obtain ⟨_,r,_,_,_,hr⟩ := finite_grid hc
  exact local_noise (div_le_div_of_nonneg_right ha hc.le) ⟨r,hr.trans_le (le_abs_self _)⟩

/-- Openness of the violation for a single finite run gives the strict inequality. -/
theorem sharp_lower {C : ℝ} (hc : 1 ≤ C) : 0.14798844 < uStar C := by
  have hp : 0<C := zero_lt_one.trans_le hc
  rw [uStar,mul_comm,← div_lt_iff₀ hp]
  exact (winning_iff hc (by positivity)).mp (fourier_win hp le_rfl)

theorem overlap_upper {C : ℝ} (hc : 1 ≤ C) :
    kStar C < 1 / √(1+0.14798844/C^2) := by
  have hp : 0<C := zero_lt_one.trans_le hc
  rw [physical_threshold hc]
  apply one_div_lt_one_div_of_lt (by positivity)
  exact Real.sqrt_lt_sqrt (by positivity) (add_lt_add_right
    (div_lt_div_of_pos_right (sharp_lower hc) (by positivity : 0<C^2)) 1)

end Mediation.Ridge
