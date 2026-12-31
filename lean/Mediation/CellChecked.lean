import Mediation.CellAverage

/-! A checked interaction edge requires just two positive boosted
two-axis tests. Both use the lower frequency constraint of the cell. -/

noncomputable section
namespace Mediation.Cell
open scoped Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory Matrix Mediation.Field Mediation.Overlap
open Mediation.Twin Mediation.Ridge Mediation.Planes
set_option maxHeartbeats 2600000

variable {β : Type} [Fintype β] [DecidableEq β]

def PairTest.energy (P : PairTest β) (n : ℝ) (m : ℤ)
    (F : ℤ → ℝ) (q v : ℝ) :=
  axisAverage P.o P.L P.x n m F (pop q) (1-pop q) v ^ 2 +
  axisAverage P.o P.R P.y n m F (pop q) (1-pop q) v ^ 2

def Checked (ω h n : ℝ) (m : ℤ) (F : ℤ → ℝ) (q v I : ℝ) : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (P : PairTest α), ω ≤ P.o.ω →
  ∀ r s : ℝ, r^2+s^2=1 →
    |r*axisAverage P.o P.L P.x n m F (pop q) (1-pop q) v +
      s*axisAverage P.o P.R P.y n m F (pop q) (1-pop q) v| ≤ margin h n I

def EnergyChecked (ω h n : ℝ) (m : ℤ) (F : ℤ → ℝ) (q v I : ℝ) : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (P : PairTest α), ω ≤ P.o.ω →
    P.energy n m F q v ≤ 1 - 3*(splineError h n + I)

structure Rule where
  n : ℤ
  m : ℤ
  F : ℤ → ℝ

structure Rule.Valid (T : Rule) (ω h l p u I : ℝ) : Prop where
  step : 0 < T.n
  weights : Weights (h/(T.n:ℝ)^2) T.m T.F
  visibility : |boost l p*exp (-u*h)| ≤ 1
  low : Checked ω h T.n T.m T.F l (boost l p*exp (-u*h)) I
  high : Checked ω h T.n T.m T.F p (boost l p*exp (-u*h)) I

variable {ω h n l p q v u I r s : ℝ} {m : ℤ} {F : ℤ → ℝ} {T : Rule}

theorem Checked.of_energy (c : EnergyChecked ω h n m F q v I) :
    Checked ω h n m F q v I := by
  intro α i j P hw r s unit
  exact pair_margin unit (c P hw)

theorem PairTest.phase_energy (P : PairTest β) (n : ℝ) (m : ℤ)
    (F : ℤ → ℝ) (q v : ℝ) :
    P.phase.energy n m F q v = P.energy n m F q (-v) := by
  simp only [PairTest.phase,energy,phase_average]

theorem Checked.convert (c : Checked ω h n m F q v I) (P : PairTest β)
    (hw : ω ≤ P.o.ω) (hv : |v| ≤ 1) (unit : r^2+s^2=1) :
    FiniteCorner (P.left r s) (P.right r s) (P.cross r s)
      n m F q v (margin h n I) := by
  have a := pop_nonneg q
  have b := (complement_pos q).le
  have e : pop q+(1-pop q) = 1 := by ring
  have k := c P.phase hw r s unit
  simp only [PairTest.phase,phase_average] at k
  constructor
  · rw [P.quadrature_eq r s n m F a b e hv]
    exact c P hw r s unit
  · rw [P.quadrature_eq r s n m F a b e (show |-v| ≤ 1 by rw [abs_neg]; exact hv)]
    exact k

theorem Rule.Valid.convert (c : T.Valid ω h l p u I) (P : PairTest β)
    (hw : ω ≤ P.o.ω) (unit : r^2+s^2=1) :
    FiniteEdge (P.left r s) (P.right r s) (P.cross r s)
      h l p u I T.n T.m T.F :=
  ⟨by exact_mod_cast c.step,c.weights,c.visibility,
    Checked.convert c.low P hw c.visibility unit,Checked.convert c.high P hw c.visibility unit⟩

theorem Tests.attenuate {L R E : ℝ → ℝ} {M a b w D : ℝ}
    (t : Tests L R E M) (hh : 0 < h) (le : |w| ≤ |v|)
    (pos : |score L R E h a b v| ≤ D) (neg : |score L R E h a b (-v)| ≤ D) :
    |score L R E h a b w| ≤ D := by
  rw [t.score_eq hh] at pos neg ⊢
  rw [mul_neg,neg_mul,← sub_eq_add_neg] at neg
  have e := signed_sum pos neg
  apply (abs_add_le _ _).trans
  apply le_trans _ e
  apply add_le_add_right
  simp only [abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (by positivity)) (abs_nonneg _)

theorem PairTest.phase_score (P : PairTest β) (h r s a b v : ℝ) :
    score (P.phase.left r s) (P.phase.right r s) (P.phase.cross r s) h a b v =
      score (P.left r s) (P.right r s) (P.cross r s) h a b (-v) := by
  change expect (density h) (response _ _ _ a b v) = expect (density h) (response _ _ _ a b (-v))
  unfold expect
  apply integral_congr_ae
  filter_upwards with t
  rw [P.phase.response_eq,P.response_eq]
  simp only [PairTest.phase,phase_response]

end Mediation.Cell
