import Mediation.HeraldStrip

/-! Appendix D. All six rank-three blocks, including repeated weights
and the singular endpoint of the strip. -/

noncomputable section
namespace Mediation.Herald
open Mediation.Geometry
set_option maxHeartbeats 2600000

def multiplier (s a m : ℝ) := m^2+a*s*(2*m+s)

theorem strip_blocks {s a y z m : ℝ} (hs : 0 < s) (lo : 4/3 ≤ a) (hi : a ≤ critical)
    (hz : 0 ≤ z) (hz' : z ≤ m) (hy : m ≤ y) (hm2 : m^2 ≤ a*s^2) :
    blocks ((y-z)^2) (y^2+z^2+2*a*s*(y+z+s)) ((y+z+2*s)*(y+z+2*a*s))
      (y^2+z^2+2*s*(y+z)+2*a*s^2) (y*z+a*s*(y+z+s)) (multiplier s a m) := by
  have hm := hz.trans hz'
  have yp := hm.trans hy
  have ap : 0 ≤ a := by linarith
  have aa : 0 ≤ 2-a := by linarith only [hi,critical_bounds]
  constructor
  · rw [criterion (sq_nonneg _) (by positivity)]
    let g := y*z+a*s*(y+z+s)
    have h1 : 0 ≤ (y-z)*(y+a*s) + (multiplier s a m - g) := by
      unfold multiplier g
      linarith only [sq_nonneg (y-z),mul_nonneg (sub_nonneg.mpr hz')
        (show 0 ≤ m+z+2*a*s by positivity)]
    have h2 : 0 ≤ (y-z)*(y+a*s) - (multiplier s a m - g) := by
      unfold multiplier g
      linarith only [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ y+m+2*a*s by positivity)]
    have h3 : 0 ≤ (y-z)^2*(z^2+2*a*s*z + a*(2-a)*s^2) := by positivity
    change (multiplier s a m-g)^2 + (0:ℝ)^2 ≤ _
    linarith only [mul_nonneg h1 h2,h3]
  · rw [criterion (by positivity) (by positivity)]
    have p := strip_det lo hi (div_nonneg hz hs.le) (div_le_div_of_nonneg_right hz' hs.le)
      (div_le_div_of_nonneg_right hy hs.le) (by rw [div_pow, div_le_iff₀ (by positivity)]; exact hm2)
    field_simp at p
    unfold multiplier
    linarith only [p]

theorem strip_axis {s a x y z m : ℝ} (hs : 0 < s) (lo : 4/3 ≤ a) (hi : a ≤ critical)
    (hz : 0 ≤ z) (hz' : z ≤ m) (hy : m ≤ y) (hm2 : m^2 ≤ a*s^2)
    (sum : x+y+z=1-s) (eq : pair x y z = a*s^2) :
    axisTest (multiplier s a m) (s+x) (s+y) (s+z)
      (2*(x+a*s)) (2*(y+a*s)) (2*(z+a*s)) := by
  have mass : 2*(x+a*s)*(s+x) + (2*(y+a*s)*(s+y)+2*(z+a*s)*(s+z)) =
      2*(1-s+a*s) := by
    unfold pair at eq
    linear_combination 2*(x+y+z+1+a*s)*sum - 4*eq
  dsimp only [axisTest]
  rw [mass, show x = 1-s-y-z by linarith only [sum]]
  convert strip_blocks hs lo hi hz hz' hy hm2 using 1 <;> ring

/-- The lower barrier is a consequence of the Pauli equation on the strip.
The sorted masses are used only at the evaluation point. -/
theorem first_slope {s a x y z : ℝ} (hs : 0 < s) (lo : 4/3 ≤ a) (hi : a ≤ critical)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (sum : x+y+z=1-s) (eq : pair x y z = a*s^2) (f : Frame) :
    let T := diagonal (spin s x y z) f
    0 ≤ moment x y z T - 2*a*s*speed T := by
  have yp := hz.trans hzy
  have xp := yp.trans hyx
  have y2 : y^2 ≤ a*s^2 := by
    unfold pair at eq
    linarith only [eq,mul_nonneg (sub_nonneg.mpr hyx) yp, mul_nonneg xp hz, mul_nonneg yp hz]
  have h := weighted (spin s x y z) ![2*(x+a*s),2*(y+a*s),2*(z+a*s)] f (multiplier s a y)
    (strip_axis hs lo hi hz hzy le_rfl y2 sum eq)
    (strip_axis (x:=y) (y:=x) hs lo hi hz hzy hyx y2
      (by linarith only [sum]) (by unfold pair at *; linarith only [eq]))
    (strip_axis (x:=z) (y:=x) hs lo hi yp le_rfl hyx y2
      (by linarith only [sum]) (by unfold pair at *; linarith only [eq]))
  simp [Fin.sum_univ_three, moment, speed] at h ⊢
  linarith only [h]

end Mediation.Herald
