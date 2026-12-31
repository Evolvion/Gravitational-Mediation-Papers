import Mediation.HeraldStrip
import Mediation.GainIntegral

/-! Appendix D, full-rank parameter ranges and the normalized triplet
circle. The estimates hold at the isotropic point t=0. -/

noncomputable section
namespace Mediation.Herald
open Real Mediation.Limits Set
set_option maxHeartbeats 2400000

def w₀ : ℝ := 1-√2/2
def span (t : ℝ) := (2-t)/3
def beta (t : ℝ) := w₀/span t
def energy (t : ℝ) := (1+2*t^2)/3
def den (t : ℝ) := 1-beta t*energy t
def charge (b x : ℝ) := x*(1-b*x)
def gap (t x : ℝ) := x-(1+t)/3

theorem w_eq : w₀ = 1-1/√2 := by
  have r := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold w₀
  field_simp
  linarith only [r]

theorem w_range : 0.292 ≤ w₀ ∧ w₀ ≤ 0.293 := by
  unfold w₀
  constructor <;> linarith only [radicals]

theorem span_range {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    1/2 ≤ span t ∧ span t ≤ 2/3 := by
  unfold span
  constructor <;> linarith only [ht.1,ht.2]

theorem beta_span {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    beta t * span t = w₀ := div_mul_cancel₀ _ (by linarith only [span_range ht])

theorem beta_range {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    0.438 ≤ beta t ∧ beta t ≤ 0.586 := by
  have sh := span_range ht
  have hp : 0 < span t := by linarith
  rw [beta, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith only [sh,w_range]

theorem energy_range {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    1/3 ≤ energy t ∧ energy t ≤ 1/2 := by
  unfold energy
  constructor <;> nlinarith only [ht.1,ht.2,sq_nonneg t]

theorem den_range {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    0 < den t ∧ den t ≤ 1 := by
  have b := beta_range ht
  have e := energy_range ht
  unfold den
  constructor <;> nlinarith only [b,e]

theorem q_den {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) : Q t * beta t = 3*den t := by
  have b := beta_span ht
  have wp : 0 < w₀ := by linarith only [w_range]
  rw [Q,← w_eq,den,energy]
  unfold span at b
  field_simp
  linear_combination 3*b

theorem q_range {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) : 3 ≤ Q t ∧ Q t ≤ 6 := by
  have e : 5 ≤ (2-t)/w₀ ∧ (2-t)/w₀ ≤ 7 := by
    have wp : 0 < w₀ := by linarith only [w_range]
    rw [le_div_iff₀ wp, div_le_iff₀ wp]
    constructor <;> linarith only [ht.1,ht.2,w_range]
  rw [Q,← w_eq]
  constructor <;> nlinarith only [ht.1,ht.2,e,sq_nonneg t]

structure Shape (x y z t : ℝ) : Prop where
  z0 : 0 ≤ z
  zy : z ≤ y
  yx : y ≤ x
  sum : x+y+z=1
  ht : t ∈ Icc (0:ℝ) (1/2)
  circle : x^2+y^2+z^2=energy t

namespace Shape
variable {x y z t : ℝ} (p : Shape x y z t)
include p

theorem gap_identity : t^2=(x-y)^2+(x-y)*(y-z)+(y-z)^2 := by
  have e := p.circle
  unfold energy at e
  linear_combination (x+y+z+1)/2 * p.sum - 3/2*e

theorem x_range : (1+t)/3 ≤ x ∧ x ≤ (1+2*t)/3 := by
  have eq := p.gap_identity
  have e : 3*x-1 = 2*(x-y)+(y-z) := by linarith only [p.sum]
  have u : t ≤ 3*x-1 := by
    rw [e]
    apply le_of_sq_le_sq _ (by linarith only [p.yx,p.zy])
    linarith only [eq,sq_nonneg (x-y),
      mul_nonneg (sub_nonneg.mpr p.yx) (sub_nonneg.mpr p.zy)]
  have v : 3*x-1 ≤ 2*t := by
    rw [e]
    apply le_of_sq_le_sq _ (by linarith only [p.ht.1])
    linarith only [eq,sq_nonneg (y-z)]
  constructor <;> linarith only [u,v]

theorem limits : x ≤ 2/3 ∧ y ≤ (1+t)/3 ∧ 0 ≤ y ∧ 0 ≤ x := by
  have h : 3*y-1 ≤ t := by
    rw [show 3*y-1 = y-z-(x-y) by linarith only [p.sum]]
    apply le_of_sq_le_sq _ p.ht.1
    linarith only [p.gap_identity,mul_nonneg (sub_nonneg.mpr p.yx) (sub_nonneg.mpr p.zy)]
  exact ⟨by linarith only [p.x_range,p.ht.2],by linarith only [h],p.z0.trans p.zy,
    (p.z0.trans p.zy).trans p.yx⟩

theorem gap_range : 0 ≤ gap t x ∧ gap t x ≤ t/3 := by
  unfold gap
  constructor <;> linarith only [p.x_range]

theorem transverse : y-z ≤ t-gap t x := by
  have eq : (y-z)^2 = t^2-2*t*gap t x-3*(gap t x)^2 := by
    unfold gap
    linear_combination -4/3*p.gap_identity + (5*x-y-z-1)/3*p.sum
  apply le_of_sq_le_sq _ (by linarith only [p.gap_range,p.ht.1])
  linarith only [eq,sq_nonneg (gap t x)]

theorem pair_sums :
    1/3 ≤ y+z ∧ y+z ≤ span t ∧ span t ≤ x+z ∧ x+z ≤ x+y ∧ x+y ≤ 1 := by
  unfold span
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [p.sum,p.limits,p.x_range,p.zy,p.z0]

theorem charge_sum : charge (beta t) x + charge (beta t) y + charge (beta t) z = den t := by
  unfold charge den
  linear_combination p.sum - beta t * p.circle

theorem pair_balance :
    2*(y-z)*(span t-y-z) ≤ (x-y)*(x+y-span t) := by
  have e : (x-y)*(x+y-span t) - 2*(y-z)*(span t-y-z) =
      3/2*gap t x*(t+gap t x-(y-z)) := by
    unfold gap span
    linear_combination (-x+8*y-10*z+1-t)/6 * p.sum + 1/3*p.gap_identity
  have u : 0 ≤ t+gap t x-(y-z) := by linarith only [p.transverse,p.gap_range]
  linarith only [e,mul_nonneg p.gap_range.1 u]

end Shape
end Mediation.Herald
