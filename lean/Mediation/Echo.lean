import Mediation.Geometry

/-! Best retained inverse-distance signal, with shared scaled trajectories,
a normalized signed time budget and exact cancellation of inverse seventh power.
Distances range from 30 to 40 in the benchmark, so x=30/D ranges from 3/4 to 1.
-/
noncomputable section
namespace Mediation.Echo
set_option maxHeartbeats 1300000

def beta : ℝ := (1+3/4)/(1+(3/4:ℝ)^7)
def radius : ℝ := 1443/2653

theorem seventh (a b : ℝ) (ha : 3/4 ≤ a) (hab : a ≤ b) :
    b - beta*b^7 ≤ a - beta*a^7 := by
  let z := b-a
  have hz : 0 ≤ z := sub_nonneg.mpr hab
  have pa : 0 ≤ a := by linarith
  have hp : (3/4:ℝ)^6 ≤ a^6 := pow_le_pow_left₀ (by norm_num) ha 6
  have eq : b^7 - a^7 =
      7*a^6*z+21*a^5*z^2+35*a^4*z^3+35*a^3*z^4+21*a^2*z^5+7*a*z^6+z^7 := by
    unfold z
    ring
  have h : 7*(3/4:ℝ)^6*z ≤ b^7-a^7 := by
    rw [eq]
    have hm : 0 ≤ 21*a^5*z^2+35*a^4*z^3+35*a^3*z^4+21*a^2*z^5+7*a*z^6+z^7 := by
      positivity
    linarith only [hm,mul_le_mul_of_nonneg_right hp hz]
  unfold beta
  unfold z at h
  linarith only [h,hab]

theorem bound (x : ℝ) (hx : 3/4 ≤ x) (h1 : x ≤ 1) :
    |x-beta*x^7| ≤ radius := by
  have hl := seventh x 1 hx h1
  have hu := seventh (3/4) x le_rfl hx
  have he : 1-beta*1^7 = -radius := by norm_num [beta,radius]
  have hf : 3/4-beta*(3/4)^7 = radius := by norm_num [beta,radius]
  exact abs_le.mpr ⟨le_trans he.ge hl,hu.trans hf.le⟩

theorem optimal {ι : Type*} (F : Finset ι) (x w : ι → ℝ)
    (lo : ∀ i ∈ F, 3/4 ≤ x i) (hi : ∀ i ∈ F, x i ≤ 1)
    (ht : ∑ i ∈ F, |w i| ≤ 1)
    (hc : ∑ i ∈ F, w i*(x i)^7=0) :
    |∑ i ∈ F, w i*x i| ≤ radius := by
  have he : (∑ i ∈ F, w i*(x i-beta*(x i)^7)) = ∑ i ∈ F, w i*x i := by
    simp only [mul_sub,Finset.sum_sub_distrib,mul_left_comm (w _) beta,← Finset.mul_sum,
      hc,mul_zero,sub_zero]
  rw [← he]
  apply (Finset.abs_sum_le_sum_abs _ F).trans
  calc
    _ ≤ ∑ i ∈ F, |w i| * radius := by
      apply Finset.sum_le_sum
      intro i h
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (bound (x i) (lo i h) (hi i h)) (abs_nonneg _)
    _ ≤ radius := by
      rw [← Finset.sum_mul]
      simpa using mul_le_mul_of_nonneg_right ht (show 0 ≤ radius by norm_num [radius])

theorem achieved :
    let far : ℝ := 16384/18571
    let near : ℝ := -(2187/18571)
    |far|+|near|=1 ∧ far*(3/4)^7+near=0 ∧
    far*(3/4)+near=radius ∧ (far*(3/4)+near)/(3/4)=1924/2653 := by
  norm_num [radius]

end Mediation.Echo
