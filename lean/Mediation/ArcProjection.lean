import Mediation.ArcNorm
import Mediation.ArcExact

/-! Spectral projections of a multiplier. The only remaining radicals
are independent of the degree being summed, so the charge is rational
in the spectral and angular parameters. -/

noncomputable section
namespace Mediation.ArcPoly
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

variable {g : Mesh} {y : ℝ} {m j l : ℕ}

def common (g : Mesh) (y : ℝ) (m j : ℕ) :=
  eps m * (fac (j+m)/fac (j-m)) * (1-u g^2)^(2*m+1) * (1-cosine g y^2)^m

def pieces (h : Valid g) (y : ℝ) (b : Bool) (m j l : ℕ) :=
  if m ≤ l then q h (2*m) (j-m) (l-m) * (ratio l m * P g y l m * coeff g y b l m)
    else 0

def series (h : Valid g) (y : ℝ) (b : Bool) (m j : ℕ) :=
  ∑ l ∈ support g, pieces h y b m j l

theorem eps_pos (m : ℕ) : 0 < eps m := by unfold eps;split <;> norm_num

theorem common_pos (h : Valid g) (hy : 0 ≤ y) (m j : ℕ) : 0 < common g y m j :=
  mul_pos (mul_pos (mul_pos (eps_pos _) (div_pos (fac_pos _) (fac_pos _)))
    (pow_pos (disk_sq (disk h)) _)) (pow_pos (sine_pos h hy) _)

theorem weight_fac (hm : m ≤ l) :
    Harmonic.weight (2*m) (l-m)^2 = fac (l+m) / (fac (l-m)*fac (2*m)) := by
  rw [weight_sq,choose_quotient,show l-m+2*m = l+m by omega]

theorem root_ratio (h : Valid g) (hy : 0 ≤ y) (hj : m ≤ j) (hl : m ≤ l) :
    Harmonic.weight (2*m) (j-m) / Harmonic.weight (2*m) (l-m) *
      Real.sqrt (1-u g^2)^(2*m+1) *
      Real.sqrt (eps m * ratio l m * (1-cosine g y^2)^m) =
    Real.sqrt (common g y m j) * ratio l m := by
  have hw := weight_pos (2*m) (l-m)
  have hw' := weight_pos (2*m) (j-m)
  have hr := ratio_pos l m
  have hp := mul_pos (mul_pos (eps_pos m) hr) (pow_pos (sine_pos h hy) m)
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,div_pow,weight_fac hj,weight_fac hl,
    ← pow_mul, mul_comm (2*m+1) 2,pow_mul,Real.sq_sqrt (show 0 ≤ 1-u g^2 from (disk_sq (disk h)).le),
    Real.sq_sqrt hp.le,mul_pow,Real.sq_sqrt (common_pos h hy _ _).le,common,ratio]
  have := fac_pos (j-m)
  have := fac_pos (l+m)
  have := fac_pos (l-m)
  have := fac_pos (2*m)
  field_simp

theorem projected_term (h : Valid g) (hy : 0 ≤ y) (b : Bool) (hj : m ≤ j) (l : ℕ) :
    forbidden g y b l (2*m) * transform (2*m) (disk h) (e (j-m)) (l-m) =
      Real.sqrt (common g y m j) * pieces h y b m j l := by
  rw [pieces]
  split
  · rename_i hl
    rw [forbidden_at h _ _ hl,transformed]
    have he := root_ratio h hy hj hl
    linear_combination P g y l m * coeff g y b l m * q h (2*m) (j-m) (l-m) * he
  · rename_i hl
    have hz := forbidden_graded g y b (support g ∪ {l}) l (by simp) (2*m)
      (by rw [order_even];omega)
    rw [hz,zero_mul,mul_zero]

theorem projected (h : Valid g) (hy : 0 ≤ y) (b : Bool) (hj : m ≤ j) :
    transform (2*m) (disk h) (row (support g) (forbidden g y b) (2*m)) (j-m) ^ 2 =
      common g y m j * series h y b m j ^ 2 := by
  have he : transform (2*m) (disk h) (row (support g) (forbidden g y b) (2*m)) (j-m) =
      Real.sqrt (common g y m j) * series h y b m j := by
    rw [← coordinate,← self_dual,row,order_even,inner_sum,series,Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_smul_right,real_inner_comm,coordinate]
    exact projected_term h hy b hj l
  rw [he,mul_pow,Real.sq_sqrt (common_pos h hy _ _).le]

end Mediation.ArcPoly
