import Mediation.CellOffset

/-! Composition of the positive quadrature, the boosted population
check and the interaction interpolation. The only score checks are
at the four corners, with independent finite rules at the two edges. -/

noncomputable section
namespace Mediation.Cell
open MeasureTheory Real
set_option maxHeartbeats 1500000

structure Responses (L R E : ℝ → ℝ) : Prop where
  cl : Continuous L
  cr : Continuous R
  ce : Continuous E
  tests : Tests L R E (√2)
  combined : ∀ a b v, 0 ≤ a → 0 ≤ b → a+b=1 → |v| ≤ 1 →
    ∀ t, |response L R E a b v t| ≤ √2

def margin (h n I : ℝ) := 1 - 3/2*(splineError h n + I)

def FiniteCorner (L R E : ℝ → ℝ) (n : ℝ) (m : ℤ) (F : ℤ → ℝ) (q v D : ℝ) : Prop :=
  |quadrature L R E n m F (pop q) (1-pop q) v| ≤ D ∧
  |quadrature L R E n m F (pop q) (1-pop q) (-v)| ≤ D

structure FiniteEdge (L R E : ℝ → ℝ) (h l p u I : ℝ) (n : ℝ) (m : ℤ) (F : ℤ → ℝ) : Prop where
  step : 0 < n
  weights : Weights (h/n^2) m F
  visibility : |boost l p*exp (-u*h)| ≤ 1
  low : FiniteCorner L R E n m F l (boost l p*exp (-u*h)) (margin h n I)
  high : FiniteCorner L R E n m F p (boost l p*exp (-u*h)) (margin h n I)

variable {L R E : ℝ → ℝ} {a b h n z y l p q u v I : ℝ} {m : ℤ} {F : ℤ → ℝ}

theorem spline_nonneg (h n : ℝ) : 0 ≤ splineError h n := by unfold splineError; positivity

theorem interaction_nonneg (z y : ℝ) : 0 ≤ interactionError z y := by
  unfold interactionError
  positivity

theorem pay_margin {x y : ℝ} (hi : 0 ≤ I) (e : |x-y| ≤ splineError h n*√2)
    (b : |y| ≤ margin h n I) : |x| ≤ 1-I*√2 := by
  have p := mul_le_mul_of_nonneg_left (show √2 ≤ (3:ℝ)/2 by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])
    (add_nonneg (spline_nonneg h n) hi)
  unfold margin at b
  exact abs_le.mpr ⟨by linarith only [p,(abs_le.mp e).1,(abs_le.mp b).1],
    by linarith only [p,(abs_le.mp e).2,(abs_le.mp b).2]⟩

theorem FiniteCorner.transfer (c : FiniteCorner L R E n m F q v (margin h n I))
    (r : Responses L R E) (hh : 0 < h) (hn : 0 < n) (hi : 0 ≤ I)
    (w : Weights (h/n^2) m F) (hv : |v| ≤ 1) : Corner L R E h q v (1-I*√2) := by
  have a := pop_nonneg q
  have b := (complement_pos q).le
  have e : pop q + (1-pop q) = 1 := by ring
  exact ⟨pay_margin hi (w.quadrature_error hh hn r.cl r.cr r.ce
    (r.combined _ _ _ a b e hv)) c.1,
    pay_margin hi (w.quadrature_error hh hn r.cl r.cr r.ce
      (r.combined _ _ _ a b e (by rw [abs_neg]; exact hv))) c.2⟩

theorem FiniteEdge.transfer (c : FiniteEdge L R E h l p u I n m F)
    (r : Responses L R E) (hh : 0 < h) (hi : 0 ≤ I) : Edge L R E h l p u (1-I*√2) :=
  ⟨c.low.transfer r hh c.step hi c.weights c.visibility,
    c.high.transfer r hh c.step hi c.weights c.visibility⟩

theorem Responses.threshold {n' : ℝ} {m' : ℤ} {F' : ℤ → ℝ}
    (r : Responses L R E) (hz : 0 < z) (hh : z ≤ h) (hy : h ≤ y)
    (hl : 0 < l) (hq : l ≤ q) (hp : q ≤ p) (hu : 0 ≤ u)
    (low : FiniteEdge L R E z l p u (interactionError z y) n m F)
    (high : FiniteEdge L R E y l p u (interactionError z y) n' m' F') :
    |score L R E h (pop q) (1-pop q) (exp (-u*h))| ≤ 1 :=
  r.tests.half_CHSH hz hh hy hl hq hp hu
    (low.transfer r hz (interaction_nonneg _ _))
    (high.transfer r ((hz.trans_le hh).trans_le hy) (interaction_nonneg _ _))

end Mediation.Cell
