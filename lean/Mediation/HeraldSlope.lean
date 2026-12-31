import Mediation.HeraldFullBlocks

/-! Appendix D, full-rank slope from the normalized Pauli equation.
The differentiation variable is u=t², regular at a balanced triplet. -/

noncomputable section
namespace Mediation.Herald
open Real Set Mediation.Limits
set_option maxHeartbeats 3200000

def odds (s : ℝ) := (1+s)/(1-s)
def spread (s e : ℝ) := 1-3*e/(1-s)^2
def velocity (s e ds de : ℝ) := -(3*de/(1-s)^2+6*e*ds/(1-s)^3)
def slopeGain (s e t ds de : ℝ) := ds/(1-s^2) + velocity s e ds de/(2*Q t)

def weights (t L x y z : ℝ) : Mediation.Spin.Axis :=
  ![den t+leg t L y+leg t L z-leg t L x,den t+leg t L x+leg t L z-leg t L y,
    den t+leg t L x+leg t L y-leg t L z]

theorem normalize {s e x y z t : ℝ} (hs : s < 1) (hz : 0 ≤ z)
    (zy : z ≤ y) (yx : y ≤ x) (sum : x+y+z=1-s) (he : e = pair x y z)
    (ht : t ∈ Icc (0:ℝ) (1/2)) (eq : t^2 = spread s e) :
    Shape (x/(1-s)) (y/(1-s)) (z/(1-s)) t := by
  have p := sub_pos.mpr hs
  refine ⟨div_nonneg hz p.le,div_le_div_of_nonneg_right zy p.le,
    div_le_div_of_nonneg_right yx p.le,?_,ht,?_⟩
  · rw [← add_div,← add_div,sum,div_self p.ne']
  · rw [energy,eq,spread,he,pair]
    field_simp
    linear_combination 3*(x+y+z+1-s)*sum

theorem gain_weighted {s t x y z : ℝ} (p : Shape x y z t) (hs : s < 1)
    (hl : 1.85 ≤ odds s) (bound : level t ≤ (odds s)^2) (f : Frame) :
    0 ≤ ∑ i, weights t (odds s) x y z i *
      diagonal (spin s ((1-s)*x) ((1-s)*y) ((1-s)*z)) f i := by
  let L := odds s
  have el : (1-s)*L = 1+s := mul_div_cancel₀ _ (sub_pos.mpr hs).ne'
  obtain ⟨p0,p1,p2⟩ := three_plus p
  obtain ⟨m0,m1,m2⟩ := three_minus p hl bound
  obtain ⟨xu,_,yp,xp⟩ := p.limits
  have b0 := full_axis p.ht hl hs el xp xu yp p.z0 p.sum p.charge_sum p0 m0
  have b1 := full_axis p.ht hl hs el yp (p.yx.trans xu) xp p.z0
    (by linarith only [p.sum]) (by linarith only [p.charge_sum]) p1 m1
  have b2 := full_axis p.ht hl hs el p.z0 (p.zy.trans (p.yx.trans xu)) xp yp
    (by linarith only [p.sum]) (by linarith only [p.charge_sum]) p2 m2
  apply weighted _ _ _ (L*(1-s)*center (beta t) y z)
  · exact b0
  · convert b1 using 1 <;> first | rfl | (simp [weights]; ring)
  · convert b2 using 1 <;> first | rfl | (simp [weights]; ring)

theorem gain_formula {s e t : ℝ} (hs : 0 ≤ s) (hu : s < 1) (ht : t ∈ Icc (0:ℝ) (1/2))
    (eq : t^2 = spread s e) (ds de : ℝ) :
    -4*den t*(1+s)*slopeGain s e t ds de =
      -2*(den t + odds s*(1-beta t))*ds + 2*odds s*beta t/(1-s)*de := by
  have r := sub_pos.mpr hu
  have qp := q_pos ht
  have c : den t = 1-beta t*(1-2*e/(1-s)^2) := by
    rw [den,energy,eq,spread]
    ring
  have a : 3*den t/Q t = beta t := by
    rw [div_eq_iff qp.ne']
    linarith only [q_den ht]
  rw [← a]
  unfold slopeGain velocity odds
  rw [show 1-s^2 = (1-s)*(1+s) by ring]
  have z : 0 < 1+s := by linarith
  have d : den t = 1-3*den t/Q t*(1-2*e/(1-s)^2) := by rw [a,c]
  field_simp at d ⊢
  linear_combination -4*(1+s)*ds * d

theorem second_slope {s e x y z t : ℝ} (hs : 0 ≤ s) (hu : s < 1) (hz : 0 ≤ z)
    (zy : z ≤ y) (yx : y ≤ x) (sum : x+y+z=1-s) (he : e = pair x y z)
    (ht : t ∈ Icc (0:ℝ) (1/2)) (eq : t^2 = spread s e)
    (hl : 1.85 ≤ odds s) (bound : level t ≤ (odds s)^2) (f : Frame) :
    let T := diagonal (spin s x y z) f
    slopeGain s e t (speed T) (moment x y z T) ≤ 0 := by
  let T := diagonal (spin s x y z) f
  have p := normalize hu hz zy yx sum he ht eq
  have h := gain_weighted p hu hl bound f
  have rp := sub_pos.mpr hu
  rw [mul_div_cancel₀ _ rp.ne',mul_div_cancel₀ _ rp.ne',mul_div_cancel₀ _ rp.ne'] at h
  have weighted_eq : ∑ i, weights t (odds s) (x/(1-s)) (y/(1-s)) (z/(1-s)) i * T i =
      -2*(den t+odds s*(1-beta t))*speed T + 2*odds s*beta t/(1-s)*moment x y z T := by
    simp [weights,leg,Fin.sum_univ_three,speed,moment]
    field_simp
    linear_combination -odds s*beta t*(T 0+T 1+T 2)*sum
  rw [weighted_eq,← gain_formula hs hu ht eq] at h
  apply nonpos_of_mul_nonneg_right h
  have hp := (den_range ht).1
  have sp : 0 < 1+s := by linarith
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hp) sp

end Mediation.Herald
