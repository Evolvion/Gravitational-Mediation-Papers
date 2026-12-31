import Mediation.Geometry

/-! No-violation certificate in the long-interaction regime. See exclusion.tex
for the Gaussian integral estimates and the real Hilbert space reduction. -/
noncomputable section
namespace Mediation.Exclusion
open Mediation.Geometry
set_option maxHeartbeats 1300000

def D (x y : ℝ) := 0.136*x+0.414*y
def A (y : ℝ) := 1-0.47*y
def p (x y : ℝ) := (0.05+0.22*y+0.10*x^2)*(0.1+0.423*y+0.688*x^2) - (D x y)^2

theorem small {x y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1/2) :
    (D x y)^2 ≤ (0.05+0.22*y+0.10*x^2)*(0.1+0.423*y+0.688*x^2) := by
  have b : 0 ≤ p x 0 := by
    unfold p D
    linarith only [sq_nonneg x,sq_nonneg (x^2)]
  have c : 0 ≤ p x (1/2) := by
    unfold p D
    linarith only [sq_nonneg x,sq_nonneg (x^2),sq_nonneg (x-0.235)]
  have e := mul_nonneg (show 0 ≤ 1-2*y by linarith) b
  have f := mul_nonneg h0 c
  unfold p D at e f
  unfold D
  linarith only [e,f,mul_nonneg h0 (sub_nonneg.mpr h1)]

theorem large {x y : ℝ} (h1 : 1/2 ≤ y) :
    (D x y)^2 ≤ (2.69*y-1)*(0.1+0.423*y+0.477*x^2) := by
  unfold D
  linarith only [sq_nonneg (0.136*x-0.414*y),sq_nonneg x,
    sq_nonneg (y-1/2),h1,mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg x)]

theorem determinant {x r J v g y : ℝ}
    (hr : 0 ≤ r) (hr' : r=1-x^2)
    (hj : 0 ≤ J) (hj' : J ≤ 1) (hv : 0 < v) (hv' : v ≤ 0.45)
    (hg : v*g=J) (hl : 1.05+0.26*x^2 ≤ g+J/4) (hy : y=r*J) :
    0 ≤ g-A y ∧ 0 ≤ 1-2*r*v*A y ∧
    (D x y)^2 ≤ (g-A y)*(1-2*r*v*A y) := by
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hyJ : y ≤ J := by rw [hy]; nlinarith [mul_nonneg (sq_nonneg x) hj]
  have hy1 : y ≤ 1 := hyJ.trans hj'
  have ha : 0 ≤ A y := by unfold A; linarith
  have g0 : 0 ≤ g := nonneg_of_mul_nonneg_right (by rw [hg]; exact hj) hv
  have g1 : J ≤ 0.45*g := by rw [← hg]; exact mul_le_mul_of_nonneg_right hv' g0
  have l : 0.05+0.22*y+0.10*x^2 ≤ g-A y := by
    unfold A
    rcases le_or_gt J 0.6 with h|h
    · have h' : y=J-x^2*J := by rw [hy,hr']; ring
      linarith only [h',hl,mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h),sq_nonneg x]
    · linarith only [hr,hr',g1,h,hy0]
  have u : 0.1+0.423*y+0.9*x^2*(1-0.47*y) ≤ 1-2*r*v*A y := by
    have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hv') hr) ha
    unfold A at *
    rw [hr'] at h ⊢
    linarith only [h]
  have u' : 0.1+0.423*y+0.477*x^2 ≤ 1-2*r*v*A y := by
    linarith only [u,mul_nonneg (sub_nonneg.mpr hy1) (sq_nonneg x)]
  have hh : 0 ≤ g-A y := le_trans (by positivity) l
  refine ⟨hh,le_trans (by positivity) u',?_⟩
  rcases le_total y (1/2) with h|h
  · have u'' : 0.1+0.423*y+0.688*x^2 ≤ 1-2*r*v*A y := by
      linarith only [u,mul_nonneg (sub_nonneg.mpr h) (sq_nonneg x),sq_nonneg x]
    exact (small hy0 h).trans (mul_le_mul l u'' (by positivity) hh)
  · have l' : 2.69*y-1 ≤ g-A y := by unfold A; linarith
    exact (large h).trans (mul_le_mul l' u' (by positivity) hh)

/-- The two-dimensional Gram block and the remaining transverse norm. -/
theorem gram {x r J v g y b c d t u T : ℝ}
    (hr : 0 ≤ r) (hr' : r=1-x^2)
    (hj : 0 ≤ J) (hj' : J ≤ 1) (hv : 0 < v) (hv' : v ≤ 0.45)
    (hg : v*g=J) (hl : 1.05+0.26*x^2 ≤ g+J/4) (hy : y=r*J)
    (ht : T=r*v*A y) (hb : b ≤ T) (hc : c ≤ T)
    (hd : d^2 ≤ r*v*(D x y)^2) (unit : t^2+u^2=1) :
    b+(1-r*J)*t^2+2*d*t*u+c*u^2 ≤ 1 := by
  obtain ⟨hl,hu,det⟩ := determinant hr hr' hj hj' hv hv' hg hl hy
  have h : PSD (r*J-T) (1-2*T) d 0 := by
    have e : r*J-T=r*v*(g-A y) := by rw [ht,← hg]; ring
    rw [e,ht]
    rw [show 1-2*(r*v*A y)=1-2*r*v*A y by ring]
    apply (criterion (by positivity) hu).2
    linarith only [hd,mul_le_mul_of_nonneg_left det (mul_nonneg hr hv.le)]
  have he := h t 0 u 0
  unfold form at he
  linarith only [he,hb,unit,mul_le_mul_of_nonneg_right hc (sq_nonneg u),
    congrArg (fun z : ℝ => T*z) unit]

theorem chsh {x y a b : ℝ} (h : x^2+y^2 ≤ 1) (hn : a^2+b^2=1) :
    |2*(a*x+b*y)| ≤ 2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  have e := congrArg (fun z : ℝ => z*(x^2+y^2)) hn
  linarith only [sq_nonneg (a*y-b*x),e,h]

/-- At fixed product of the two ratios in the smaller-population coupling. -/
theorem capped {s z r : ℝ} (hs : 2*r ≤ s) (hr' : r ≤ 1/3)
    (hz : 0 ≤ z) (he : z^2=1+r^2-s) :
    4*r*(1-r) ≤ s-2*r^2+2*r*z := by
  have h1 : z ≤ 1-r := by nlinarith
  linarith only [he,mul_nonneg (sub_nonneg.mpr h1)
    (show 0 ≤ 1-3*r+z by linarith)]

theorem independent {t c : ℝ} (ht : 1 ≤ t) (hc : 1 ≤ c) :
    2/(1+c) ≤ (t+1)/(t+c) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hc)]

end Mediation.Exclusion
