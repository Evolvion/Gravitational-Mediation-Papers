import Mediation.CellTangent
import Mathlib.Tactic.LinearCombination

/-! Convex interpolation on closed cells, including zero width. The
positive part of the Gaussian chord error is controlled pointwise. -/

noncomputable section
namespace Mediation.Cell
open Real Set
set_option maxHeartbeats 1400000

structure Blend (z x y r s : ℝ) : Prop where
  left : 0 ≤ r
  right : 0 ≤ s
  unit : r+s = 1
  center : r*z+s*y = x

theorem blend_exists {z x y : ℝ} (hz : z ≤ x) (hy : x ≤ y) :
    ∃ r s, Blend z x y r s := by
  have h : x ∈ segment ℝ z y := by
    rw [segment_eq_Icc (hz.trans hy)]
    exact ⟨hz,hy⟩
  obtain ⟨r,s,hr,hs,eq,atx⟩ := h
  exact ⟨r,s,hr,hs,eq,atx⟩

theorem Blend.moments {z x y r s : ℝ} (h : Blend z x y r s) :
    r*(z-x)+s*(y-x) = 0 ∧ r*(z-x)^2+s*(y-x)^2 = (x-z)*(y-x) := by
  constructor
  · linear_combination h.center - x*h.unit
  · linear_combination (z+y-2*x)*h.center + (x^2-z*y)*h.unit

theorem Blend.upper {z x y r s m c v F G : ℝ} (h : Blend z x y r s)
    (l : F ≤ v + m*(z-x) + c*(z-x)^2) (u : G ≤ v + m*(y-x) + c*(y-x)^2) :
    r*F+s*G ≤ v + c*((x-z)*(y-x)) := by
  have a := mul_le_mul_of_nonneg_left l h.left
  have b := mul_le_mul_of_nonneg_left u h.right
  linear_combination a + b + v*h.unit + m*h.moments.1 + c*h.moments.2

def variance (z x y : ℝ) := (x-z)*(y-x)/z^2

theorem variance_nonneg {z x y : ℝ} (hz : z ≤ x) (hy : x ≤ y) :
    0 ≤ variance z x y := div_nonneg
  (mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hy)) (sq_nonneg _)

theorem variance_max (z x y : ℝ) :
    variance z x y ≤ 1/4*((y-z)/z)^2 := by
  rw [variance,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (2*x-z-y)]) (sq_nonneg _)

def kernel (u h t : ℝ) := exp (-u*h) * density h t

theorem kernel_pos {x : ℝ} (hx : 0 < x) (u t : ℝ) : 0 < kernel u x t := by
  unfold kernel density
  positivity

theorem kernel_log {x : ℝ} (hx : 0 < x) (u t : ℝ) :
    log (kernel u x t) = log x / 2 - log π / 2 - (u+t^2)*x := by
  unfold kernel density
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_sqrt (by positivity),log_div hx.ne' pi_pos.ne',log_exp,log_exp]
  ring

theorem kernel_lower {z x y : ℝ} (hz : 0 < z) (hx : z ≤ x) (hy : z ≤ y) (u t : ℝ) :
    -kernel u y t ≤ -kernel u x t
      + (kernel u x t * (u+t^2-x⁻¹/2))*(y-x)
      + (kernel u x t/(4*z^2))*(y-x)^2 := by
  have px := kernel_pos (hz.trans_le hx) u t
  have py := kernel_pos (hz.trans_le hy) u t
  have e : kernel u x t * (log (kernel u y t) - log (kernel u x t) + 1) ≤ kernel u y t := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) px.le).trans_eq ?_
    rw [exp_sub,exp_log px,exp_log py,mul_div_cancel₀ _ px.ne']
  rw [kernel_log (hz.trans_le hx),kernel_log (hz.trans_le hy)] at e
  have l := mul_le_mul_of_nonneg_left (log_lower hz hx hy) px.le
  have r : kernel u x t/(4*z^2) = kernel u x t*(1/(2*z^2))/2 := by ring
  rw [r]
  linarith only [e,l]

theorem Blend.kernel_error {z x y r s : ℝ} (h : Blend z x y r s)
    (hz : 0 < z) (hx : z ≤ x) (hy : x ≤ y) (u t : ℝ) :
    kernel u x t - (r*kernel u z t + s*kernel u y t) ≤ variance z x y / 4 * kernel u x t := by
  have l := h.upper (kernel_lower hz hx le_rfl u t) (kernel_lower hz hx (hx.trans hy) u t)
  unfold variance
  linear_combination l

theorem Blend.mass_error {z x y r s u : ℝ} (h : Blend z x y r s)
    (hz : 0 < z) (hx : z ≤ x) (hy : x ≤ y) (hu : 0 ≤ u) :
    r*exp (-u*z) + s*exp (-u*y) - exp (-u*x) ≤ variance z x y / 2 := by
  have a := mass_upper hu hz hx le_rfl
  have b := mass_upper hu hz hx (hx.trans hy)
  rw [sub_eq_add_neg,← neg_mul] at a b
  have l := h.upper a b
  unfold variance
  linear_combination l

end Mediation.Cell
