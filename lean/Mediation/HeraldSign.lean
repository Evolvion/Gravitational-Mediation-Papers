import Mediation.HeraldMinus
import Mediation.Gain

/-! Appendix D. Transport the Bernstein sign certificate all the way
back to the three minus determinants at the common multiplier. -/

noncomputable section
namespace Mediation.Herald
open Real Mediation.Limits Set
set_option maxHeartbeats 3200000

def level (t : ℝ) := lambda3^2+(1-2*t)/4

def rhs (t x : ℝ) :=
  2*(den t-charge (beta t) x) + (t-gap t x)*(√2/2-beta t*gap t x)

theorem level_min {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    1.85^2 ≤ level t := by
  unfold level
  rw [lambda_sq]
  linarith only [ht.2,radicals]

theorem coordinate {x y z t : ℝ} (p : Shape x y z t) :
    ∃ v ∈ Icc (0:ℝ) 1, t*v/3 = gap t x := by
  rcases p.ht.1.eq_or_lt with h|h
  · exact ⟨0,by norm_num,by linarith only [h,p.gap_range]⟩
  refine ⟨3*gap t x/t,⟨div_nonneg (mul_nonneg (by norm_num) p.gap_range.1) h.le,
    (div_le_one h).mpr (by linarith only [p.gap_range])⟩,?_⟩
  field_simp

theorem bernstein {x y z t : ℝ} (p : Shape x y z t) :
    level t * rhs t x ^ 2 ≤
      (level t*(1-beta t*x)^2-(den t)^2)*(level t-x^2) := by
  obtain ⟨v,hv,eq⟩ := coordinate p
  have sign := Mediation.Gain.nonnegative (u:=1-2*t) (by linarith only [p.ht.2])
    (by linarith only [p.ht.1]) hv.1 hv.2
  have bs : beta t * (2-t) = 3*w₀ := by
    have h := beta_span p.ht
    unfold span at h
    linarith only [h]
  have eg : 2-t-3*w₀*x = (2-t)*(1-beta t*x) := by
    linear_combination x*bs
  have ej : 2-t-3*w₀*energy t = (2-t)*den t := by
    unfold den
    linear_combination energy t*bs
  have et : (2-t)*√2/2 - 3*w₀*gap t x = (2-t)*(√2/2-beta t*gap t x) := by
    linear_combination gap t x*bs
  have el : (7+3*√5+(1-2*t))/4 = level t := by
    rw [level,lambda_sq]
    ring
  dsimp only [Mediation.Gain.polynomial] at sign
  rw [show (1-(1-2*t))/2=t by ring,eq,show (1+t)/3+gap t x=x by unfold gap; ring,
    show 1-√2/2=w₀ by rfl,show (1+2*t^2)/3=energy t by rfl,eg,ej,et,el] at sign
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0 < 2-t by linarith only [p.ht.2]))
  unfold rhs charge
  linarith only [sign]

theorem tangent_bound {x y z t : ℝ} (p : Shape x y z t) :
    den t-charge (beta t) x + center (beta t) y z ≤ rhs t x := by
  obtain ⟨lo,h,k,d,e⟩ := p.pair_sums
  have bound := arc_tangent p.ht lo (h.trans (k.trans (d.trans e)))
  have bs : y+z=span t-gap t x := by unfold span gap; linarith only [p.sum]
  have br : beta t*(y+z) = w₀-beta t*gap t x := by
    rw [bs,mul_sub,beta_span p.ht]
  rw [br] at bound
  have b : arc (beta t) (y+z) ≤ √2/2-beta t*gap t x := by linarith only [bound]
  have e1 := mul_le_mul p.transverse b (sqrt_nonneg _) (by linarith only [p.transverse,p.zy])
  unfold center rhs
  linarith only [p.charge_sum,e1]

theorem hardest_minus {x y z t L : ℝ} (p : Shape x y z t) (hl : level t ≤ L^2) :
    minusTest t L (center (beta t) y z) x := by
  have x0 := p.limits.2.2.2
  have pos := add_nonneg (sub_nonneg.mpr (charge_bounds p.ht x0 p.limits.1).2) (center_nonneg p)
  have e := pow_le_pow_left₀ pos (tangent_bound p) 2
  have lp : 0 < level t := by linarith only [level_min p.ht]
  have xx : x^2 ≤ level t := by nlinarith only [p.limits.1,x0,level_min p.ht]
  have h := (edge_data p.ht (le_refl 1.85) x0 p.limits.1).1
  have d := sq_nonneg (edge t 1.85 x)
  rw [h] at d
  have a : 0 ≤ level t*(1-beta t*x)^2 - den t ^ 2 :=
    by linarith only [d,mul_le_mul_of_nonneg_right (level_min p.ht) (sq_nonneg (1-beta t*x))]
  exact minus_increase lp hl xx a ((mul_le_mul_of_nonneg_left e lp.le).trans (bernstein p))

theorem three_minus {x y z t L : ℝ} (p : Shape x y z t) (hl : 1.85 ≤ L)
    (bound : level t ≤ L^2) :
    let B := center (beta t) y z
    minusTest t L B x ∧ minusTest t L B y ∧ minusTest t L B z := by
  have q := hardest_minus p bound
  obtain ⟨_,_,a,b,_⟩ := p.pair_sums
  exact ⟨q,minus_comparison p.ht hl (center_nonneg p) p.limits.2.2.1 p.yx p.limits.1
    (a.trans b) q,minus_comparison p.ht hl (center_nonneg p) p.z0 (p.zy.trans p.yx)
    p.limits.1 a q⟩

end Mediation.Herald
