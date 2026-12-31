import Mediation.HeraldBlocks
import Mediation.Limits

/-! Appendix D, rank-three determinant. A direct polynomial certificate
in the gap y-m replaces the derivative test in the printed argument. -/

noncomputable section
namespace Mediation.Herald
open Real Mediation.Limits
set_option maxHeartbeats 2600000

def ratio := (1-s3)/(2*s3)
def critical := ratio^2

theorem lambda_sq : lambda3^2 = (7+3*√5)/4 := by
  unfold lambda3
  rw [div_pow, sq_sqrt (by positivity)]
  ring

theorem lambda_root : 4*lambda3^4 - 14*lambda3^2 + 1 = 0 := by
  rw [show (4:ℕ) = 2*2 by rfl, pow_mul, lambda_sq]
  linear_combination 9/4 * sq_sqrt (by norm_num : (0:ℝ) ≤ 5)

theorem ratio_eq : ratio = 1/(lambda3-1) := by
  have hp : 0 < lambda3+1 := by linarith only [lambda_interval]
  have hq : 0 < lambda3-1 := by linarith only [lambda_interval]
  unfold ratio s3
  field_simp
  ring

theorem ratio_bounds : 1.17 ≤ ratio ∧ ratio ≤ 1.18 := by
  have hq : 0 < lambda3-1 := by linarith only [lambda_interval]
  rw [ratio_eq, le_div_iff₀ hq, div_le_iff₀ hq]
  constructor <;> linarith only [lambda_interval]

theorem critical_bounds : 4/3 < critical ∧ critical < 7/5 := by
  unfold critical
  obtain ⟨hl,hu⟩ := ratio_bounds
  constructor <;> nlinarith only [hl,hu]

def quartic (x : ℝ) := 4 + 16*x + 10*x^2 - 12*x^3 - 9*x^4

theorem quartic_root : quartic ratio = 0 := by
  have hq : 0 < lambda3-1 := by linarith only [lambda_interval]
  rw [ratio_eq, quartic]
  field_simp
  linear_combination lambda_root

theorem quartic_nonneg {x : ℝ} (hx : 1 ≤ x) (h : x ≤ ratio) : 0 ≤ quartic x := by
  have hy := hx.trans h
  have xp : 0 ≤ x := by linarith
  have yp : 0 ≤ ratio := xp.trans h
  have g : 0 ≤ 9*(ratio^3+ratio^2*x+ratio*x^2+x^3) +
      12*(ratio^2+ratio*x+x^2)-10*(ratio+x)-16 := by
    have e : 1 ≤ ratio*x := one_le_mul_of_one_le_of_one_le hy hx
    have f : 1 ≤ x^3 := one_le_pow₀ hx
    have a : 0 ≤ ratio^3 + ratio^2*x + ratio*x^2 := by positivity
    nlinarith only [hx,hy,e,f,a]
  have p := mul_nonneg (sub_nonneg.mpr h) g
  have r := quartic_root
  unfold quartic at r ⊢
  linarith only [r,p]

def cubic (a m : ℝ) :=
  -4*(a-1)*m^3 + (4+6*a-9*a^2)*m^2 + (12*a-8*a^2)*m + 4*a^2

theorem cubic_nonneg {a m : ℝ} (lo : 4/3 ≤ a) (hi : a ≤ critical)
    (hm : 0 ≤ m) (hm2 : m^2 ≤ a) : 0 ≤ cubic a m := by
  have ap : 0 < a := by linarith
  have xl : 1 ≤ √a := le_sqrt_of_sq_le (by linarith)
  have xu : √a ≤ ratio := sqrt_le_iff.mpr ⟨by linarith only [ratio_bounds],hi⟩
  have xm : 0 ≤ √a-m := sub_nonneg.mpr (le_sqrt_of_sq_le hm2)
  have xe : (√a)^2 = a := sq_sqrt ap.le
  have h : cubic a (√a) = a * quartic (√a) := by
    unfold cubic quartic
    rw [show (√a)^4 = ((√a)^2)^2 by ring, show (√a)^3 = (√a)^2*√a by ring, xe]
    ring
  have q : 0 ≤ cubic a (√a) := by
    rw [h]
    exact mul_nonneg ap.le (quartic_nonneg xl xu)
  have ca : 0 ≤ 9*a^2-6*a-4 := by nlinarith [lo]
  have cp : 0 ≤ a-1 := by linarith
  apply nonneg_of_mul_nonneg_right _ (sqrt_pos.mpr ap)
  rw [show √a * cubic a m = m*cubic a (√a) + 4*a^2*(√a-m) +
      (9*a^2-6*a-4)*m*√a*(√a-m) + 4*(a-1)*m*√a*(√a-m)*(√a+m) by
        unfold cubic; ring]
  positivity

theorem strip_det {a y z m : ℝ} (lo : 4/3 ≤ a) (hi : a ≤ critical)
    (hz : 0 ≤ z) (hz' : z ≤ m) (hy : m ≤ y) (hm2 : m^2 ≤ a) :
    (m^2+y*z + a*(2+2*m+y+z))^2 ≤
      ((y+z+2)*(y+z+2*a))*(y^2+z^2+2*(y+z)+2*a) := by
  have hm := hz.trans hz'
  have ap : 0 ≤ a := by linarith
  have hu : a ≤ 7/5 := hi.trans critical_bounds.2.le
  have ae : a^2 ≤ 7/5*a := by nlinarith
  have h1 : 0 ≤ 4+10*a-a^2 := by linarith
  have h2 : 0 ≤ 8+20*a-6*a^2 := by linarith
  have h3 : 0 ≤ 8+8*a-2*a^2 := by linarith
  have h4 : 0 ≤ 16-4*a := by linarith
  have h5 : 0 ≤ (8-6*a)*m^2+12*a := by
    linarith only [hm2, ap, mul_le_mul_of_nonneg_right hu (sq_nonneg m), sq_nonneg m]
  have h6 : 0 ≤ 8+8*a-6*a^2 := by linarith
  have h7 := cubic_nonneg lo hi hm hm2
  obtain ⟨d,hd,rfl⟩ := exists_nonneg_add_of_le hy
  rw [← sub_nonneg]
  convert (show 0 ≤ cubic a m + (d^2+z^2)*(4+10*a-a^2) +
      d*m*(8+20*a-6*a^2) + d*z*(8+8*a-2*a^2) + d*m*z*(16-4*a) +
      z*((8-6*a)*m^2+12*a) + z*m*(8+8*a-6*a^2) +
      4*d*m^3 + 6*d^2*m^2 + m^2*z^2 + 12*d*m^2 +
      4*d^3*m + 2*d*m*z^2 + 12*d^2*m + 4*d*m^2*z + 6*d^2*m*z +
      2*m*z^3 + 8*m*z^2 + 4*a*d*m^2 + 6*a*d^2*m + d^4 + d^2*z^2 +
      4*d^3 + 8*d^2*z + 2*d^3*z + 2*d*z^3 + 8*d*z^2 + 2*a*d^3 +
      z^4 + 4*z^3 + 2*a*z^3 + 12*a*d by positivity) using 1
  unfold cubic
  ring

end Mediation.Herald
