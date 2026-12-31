import Mediation.CellInteraction

/-! Exact population interpolation at fixed interaction. Both choices of
coherence sign at the boosted endpoints control every interior score.
This uses the chord of the geometric mean in the population variable. -/

noncomputable section
namespace Mediation.Cell
open MeasureTheory Real
set_option maxHeartbeats 1500000

def pop (q : ℝ) := q^2/(1+q^2)
def amp (q : ℝ) := √(pop q * (1-pop q))
def boost (l u : ℝ) := (l+u)/(2*√(l*u))

variable {q l u r s : ℝ}

theorem pop_nonneg (q : ℝ) : 0 ≤ pop q := by unfold pop; positivity

theorem pop_complement (q : ℝ) : 1 - pop q = 1/(1+q^2) := by
  unfold pop
  field_simp
  ring

theorem complement_pos (q : ℝ) : 0 < 1 - pop q := by
  rw [pop_complement]
  positivity

theorem pop_le (hl : 0 ≤ l) (h : l ≤ q) : pop l ≤ pop q := by
  unfold pop
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_le_pow_left₀ hl h 2]

theorem amp_nonneg (q : ℝ) : 0 ≤ amp q := sqrt_nonneg _

theorem amp_eq (hq : 0 ≤ q) : amp q = q/(1+q^2) := by
  rw [amp,pop_complement,pop,← mul_div_mul_comm,mul_one,← sq,
    ← div_pow,Real.sqrt_sq (by positivity)]

theorem amp_chord (hl : 0 < l) (hu : 0 < u)
    (h : Blend (pop l) (pop q) (pop u) r s) :
    (l+u)*(r*amp l+s*amp u) = pop q + l*u*(1-pop q) := by
  have a : (l+u)*amp l = pop l + l*u*(1-pop l) := by
    rw [amp_eq hl.le,pop_complement,pop]
    ring
  have b : (l+u)*amp u = pop u + l*u*(1-pop u) := by
    rw [amp_eq hu.le,pop_complement,pop]
    ring
  linear_combination r*a + s*b + (1-l*u)*h.center + l*u*h.unit

theorem boost_gain (hl : 0 < l) (hu : 0 < u)
    (h : Blend (pop l) (pop q) (pop u) r s) :
    amp q ≤ boost l u * (r*amp l+s*amp u) := by
  rw [boost,div_mul_eq_mul_div,amp_chord hl hu h,le_div_iff₀ (by positivity)]
  have p := pop_nonneg q
  have b := complement_pos q
  have e : amp q * (2*√(l*u)) = 2*√(pop q)*√(l*u*(1-pop q)) := by
    rw [amp,sqrt_mul p,sqrt_mul (mul_pos hl hu).le]; ring
  rw [e]
  nlinarith only [sq_nonneg (√(pop q)-√(l*u*(1-pop q))),
    Real.sq_sqrt p,Real.sq_sqrt (mul_nonneg (mul_pos hl hu).le b.le)]

theorem signed_sum {X Y D : ℝ} (a : |X+Y| ≤ D) (b : |X-Y| ≤ D) :
    |X| + |Y| ≤ D := by
  obtain ⟨a₁,a₂⟩ := abs_le.mp a
  obtain ⟨b₁,b₂⟩ := abs_le.mp b
  rcases le_total 0 X with hx|hx <;> rcases le_total 0 Y with hy|hy <;>
    simp only [abs_of_nonneg,abs_of_nonpos,hx,hy] <;> linarith only [a₁,a₂,b₁,b₂]

theorem Blend.abs_mix {z x y r s A B D : ℝ} (h : Blend z x y r s)
    (a : |A| ≤ D) (b : |B| ≤ D) : |r*A+s*B| ≤ D := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg h.left,abs_of_nonneg h.right]
  exact (add_le_add (mul_le_mul_of_nonneg_left a h.left)
    (mul_le_mul_of_nonneg_left b h.right)).trans_eq (by rw [← add_mul,h.unit,one_mul])

def diagonalTerm (A B v : ℝ) := pop v*A+(1-pop v)*B

theorem population_mix {A B C D : ℝ} (hl : 0 < l) (hu : 0 < u)
    (h : Blend (pop l) (pop q) (pop u) r s)
    (low : |diagonalTerm A B l| + |boost l u*amp l*C| ≤ D)
    (high : |diagonalTerm A B u| + |boost l u*amp u*C| ≤ D) :
    |diagonalTerm A B q + amp q*C| ≤ D := by
  have e : diagonalTerm A B q = r*diagonalTerm A B l + s*diagonalTerm A B u := by
    unfold diagonalTerm
    linear_combination (B-A)*h.center - B*h.unit
  have bp : 0 ≤ boost l u := by unfold boost; positivity
  rw [abs_mul,abs_mul,abs_of_nonneg bp,abs_of_nonneg (amp_nonneg _)] at low high
  have c := mul_le_mul_of_nonneg_right (boost_gain hl hu h) (abs_nonneg C)
  rw [e]
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add_left (abs_add_le _ _) _)
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg h.left,abs_of_nonneg h.right,
    abs_of_nonneg (amp_nonneg _)]
  have p := mul_le_mul_of_nonneg_left low h.left
  have t := mul_le_mul_of_nonneg_left high h.right
  linear_combination p + t + c + D*h.unit

end Mediation.Cell
