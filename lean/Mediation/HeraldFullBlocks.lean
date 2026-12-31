import Mediation.HeraldSign

/-! Appendix D. Multiply all three weights by 2 D₀, a common positive
factor. Under this normalization the six determinants reduce directly
to the plus and minus tests. -/

noncomputable section
namespace Mediation.Herald
open Mediation.Geometry Set
set_option maxHeartbeats 2600000

theorem axis_reduction {M s D a c d U V W : ℝ} (h : a+c+d=1-s)
    (e : a*U+c*V+d*W=(1+s)*D)
    (psd : blocks ((W-V)*(c-d)) ((c+d)*(V+W)) ((D+U)*(1+s-a)) ((U-D)*(1+s+a))
      ((1+s)*D-a*U) M) :
    axisTest M (s+a) (s+c) (s+d) (D+V+W-U) (D+U+W-V) (D+U+V-W) := by
  have mass : (D+V+W-U)*(s+a) + ((D+U+W-V)*(s+c)+(D+U+V-W)*(s+d)) =
      U+V+W-D := by
    linear_combination (D+U+V+W)*h - 2*e
  dsimp only [axisTest]
  rw [mass]
  have aux : D+V+W-U - (s+a)*(U+V+W-D) = (c+d)*(V+W)-(U-D)*(1+s+a) := by
    linear_combination -(V+W)*h
  rw [aux]
  convert psd using 1
  · ring
  · linear_combination (D+U)/2*h - e
  · linear_combination (D+U)*h
  · linear_combination (D+U)/2*h - e
  · linear_combination (D+U)/4*h + 1/2*e

def leg (t L a : ℝ) := L*(1-beta t*a)

theorem normalized_blocks {t L R B a c d : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2))
    (hl : 1.85 ≤ L) (hr : 0 ≤ R) (ap : 0 ≤ a) (ah : a ≤ 2/3)
    (cp : 0 ≤ c) (dp : 0 ≤ d) (cd : c+d ≤ 1)
    (charges : charge (beta t) a + charge (beta t) c + charge (beta t) d = den t)
    (plus : plusTest (beta t) B c d)
    (minus : minusTest t L B a) :
    blocks ((leg t L d-leg t L c)*(R*c-R*d)) ((R*c+R*d)*(leg t L c+leg t L d))
      ((den t+leg t L a)*(R*L-R*a)) ((leg t L a-den t)*(R*L+R*a))
      (R*L*den t-R*a*leg t L a) (L*R*B) := by
  have wt : 1 ≤ leg t L a := weight_bound ht hl ah
  have bp : 0 ≤ beta t := by linarith only [beta_range ht]
  have lp : 0 ≤ L := by linarith only [hl]
  have hp := den_range ht
  have k : 0 ≤ 2-beta t*(c+d) := by
    linarith only [mul_le_mul_of_nonneg_left cd bp,beta_range ht]
  have kl : 0 ≤ leg t L c + leg t L d := by
    unfold leg
    linarith only [mul_nonneg lp k]
  have plus' : (B-(den t-charge (beta t) a))^2 ≤
      (c-d)^2*(beta t*(c+d)*(2-beta t*(c+d))) := by
    unfold plusTest at plus
    rw [← charges]
    convert plus using 1
    ring
  constructor
  · have eq : (leg t L d-leg t L c)*(R*c-R*d) = L*R*beta t*(c-d)^2 := by unfold leg; ring
    rw [eq, criterion (by positivity) (mul_nonneg (by positivity) kl)]
    unfold leg
    unfold charge at plus'
    linarith only [mul_le_mul_of_nonneg_left plus' (sq_nonneg (L*R))]
  · have e : 0 ≤ R*L-R*a := by
      linarith only [mul_nonneg hr (show 0 ≤ L-a by linarith only [hl,ah])]
    rw [criterion (mul_nonneg (by linarith only [hp,wt]) e)
      (mul_nonneg (by linarith only [hp,wt]) (by positivity))]
    unfold leg
    unfold minusTest charge at minus
    linarith only [mul_le_mul_of_nonneg_left minus (sq_nonneg R)]

theorem full_axis {t L s B a c d : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2))
    (hl : 1.85 ≤ L) (hs : s < 1) (el : (1-s)*L = 1+s)
    (ap : 0 ≤ a) (ah : a ≤ 2/3) (cp : 0 ≤ c) (dp : 0 ≤ d) (sum : a+c+d=1)
    (charges : charge (beta t) a + charge (beta t) c + charge (beta t) d = den t)
    (plus : plusTest (beta t) B c d) (minus : minusTest t L B a) :
    axisTest (L*(1-s)*B) (s+(1-s)*a) (s+(1-s)*c) (s+(1-s)*d)
      (den t+leg t L c+leg t L d-leg t L a) (den t+leg t L a+leg t L d-leg t L c)
      (den t+leg t L a+leg t L c-leg t L d) := by
  apply axis_reduction
  · linear_combination (1-s)*sum
  · unfold leg
    unfold charge at charges
    linear_combination (1-s)*L*charges + den t*el
  · rw [← el]
    exact normalized_blocks ht hl (sub_nonneg.mpr hs.le) ap ah cp dp
      (by linarith only [sum,ap]) charges plus minus

end Mediation.Herald
