import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

noncomputable section
namespace Mediation.Bell
open Real

/-- A cubic lower bound from the order-five absolute remainder. -/
theorem cubic (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) :
    1 - x + x^2/2 - x^3/6 ≤ exp (-x) := by
  have H := Real.exp_bound (x := -x) (by rwa [abs_neg, abs_of_nonneg hx]) (n:=5) (by decide)
  rw [abs_neg, abs_of_nonneg hx] at H
  have H' := (abs_le.mp H).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at H'
  linarith only [H', mul_nonneg (pow_nonneg hx 4) (sub_nonneg.mpr h1), pow_nonneg hx 4]

theorem pairing (b r : ℝ) :
    2 * exp (-b) ≤ exp (-b+r) + exp (-b-r) := by
  rw [sub_eq_add_neg, exp_add, exp_add]
  have h : 2 ≤ exp r + exp (-r) := by
    linarith [Real.add_one_le_exp r, Real.add_one_le_exp (-r)]
  linarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos (-b)).le]

def cap : ℝ := (22/7)*(1000/999)
def poly (x : ℝ) := 1-x+x^2/2-x^3/6
def vMin := poly (cap/80)
def bMin := poly (cap*(1/25+1/320))

/-- The sufficient region for the raw asymmetric Bell example. -/
structure Region (C k j δ : ℝ) : Prop where
  noise : 1 ≤ C
  overlap : k ≤ 1
  scale : 40*C ≤ j
  gap : C*j*(1-k) ≤ 1/25
  calibration : k*j*δ^2 = π

theorem attenuations {C k j δ : ℝ} (h : Region C k j δ) :
    vMin ≤ exp (-(C * δ^2 / 2)) ∧
    bMin ≤ exp (-(C * ((1-k)*(j*δ)^2+δ^2/8))) := by
  have hc := h.noise
  have hj := h.scale
  have hka := h.overlap
  have hg := h.gap
  have h0 := h.calibration
  have hj40 : 40 ≤ j := by linarith
  have hcj : 40 ≤ C*j := by
    nlinarith only [hj40, mul_nonneg (sub_nonneg.mpr hc)
      (show 0 ≤ j by linarith only [hj40])]
  have hk : 999/1000 ≤ k := by
    nlinarith only [hg, mul_nonneg (sub_nonneg.mpr hcj) (sub_nonneg.mpr hka)]
  have hu : j*δ^2 ≤ cap := by
    unfold cap
    linarith only [h0, mul_le_mul_of_nonneg_right hk
      (mul_nonneg (show 0 ≤ j by linarith only [hj40]) (sq_nonneg δ)), Real.pi_lt_d4]
  have hδ : C*δ^2 ≤ cap/40 := by
    linarith only [hu, mul_le_mul_of_nonneg_right hj (sq_nonneg δ)]
  have hb : C*((1-k)*(j*δ)^2+δ^2/8) ≤ cap * (1/25+1/320) := by
    linarith only [hδ, hu, mul_le_mul_of_nonneg_right hg
      (mul_nonneg (show 0 ≤ j by linarith only [hj40]) (sq_nonneg δ))]
  constructor
  · exact (cubic (cap/80) (by norm_num [cap]) (by norm_num [cap])).trans
      (Real.exp_le_exp.mpr (by linarith only [hδ]))
  · exact (cubic (cap*(1/25+1/320)) (by norm_num [cap]) (by norm_num [cap])).trans
      (Real.exp_le_exp.mpr (neg_le_neg hb))

/-- v is the close coherence, f and g are the exchange coherences. -/
def score (t v f g : ℝ) :=
  2 * ((25:ℝ)/36 - 5/12*(1-v) + t*(1/4 - 5/12*(1-v) + 5/36*(f+g)))

theorem score_bound {C k j δ t : ℝ} (h : Region C k j δ) (ht : 0 ≤ t) (ht2 : 2*t^2=1)
    (r : ℝ) :
    2.03057 < score t (exp (-(C*δ^2/2)))
      (exp (-(C*((1-k)*(j*δ)^2+δ^2/8))+r))
      (exp (-(C*((1-k)*(j*δ)^2+δ^2/8))-r)) := by
  obtain ⟨hv, hb⟩ := attenuations h
  have ht0 : 7071/10000 ≤ t := by nlinarith
  have ha := pairing (C*((1-k)*(j*δ)^2+δ^2/8)) r
  have hp : 0 ≤ 1/4 - 5/12*(1-vMin) + 5/36*(2*bMin) := by
    norm_num [vMin, bMin, poly, cap]
  have hrat : 2.03057 < score (7071/10000) vMin bMin bMin := by
    norm_num [score, vMin, bMin, poly, cap]
  apply hrat.trans_le
  unfold score
  have hs : 0 ≤ (1/4 - 5/12*(1-exp (-(C*δ^2/2))) +
        5/36*(exp (-(C*((1-k)*(j*δ)^2+δ^2/8))+r)+exp (-(C*((1-k)*(j*δ)^2+δ^2/8))-r))) -
        (1/4 - 5/12*(1-vMin) + 5/36*(2*bMin)) := by
    linarith only [hv,hb,ha]
  linarith only [hv, mul_le_mul_of_nonneg_right ht0 hp, mul_nonneg ht hs]

end Mediation.Bell
