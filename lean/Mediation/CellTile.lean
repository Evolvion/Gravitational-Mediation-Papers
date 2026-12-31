import Mediation.CellChecked

/-! Compact rectangles for the checked part of Paper II. A cell can use
either of the paper's rate constants, or any smaller verified rate.
The upper edge uses exactly the same orbit constraint as the lower. -/

noncomputable section
namespace Mediation.Cell
open scoped Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory Matrix Mediation.Field Mediation.Overlap
open Mediation.Twin Mediation.Ridge Mediation.Planes
set_option maxHeartbeats 2600000

variable {β : Type} [Fintype β] [DecidableEq β]

structure Rectangle where
  h₀ : ℝ
  h₁ : ℝ
  q₀ : ℝ
  q₁ : ℝ
  rate : ℝ
  low : Rule
  high : Rule

namespace Rectangle

structure Valid (T : Rectangle) : Prop where
  hz : 0 < T.h₀
  hl : 0 < T.q₀
  rate : 0 ≤ T.rate
  low : T.low.Valid (2*T.h₀) T.h₀ T.q₀ T.q₁ T.rate (interactionError T.h₀ T.h₁)
  high : T.high.Valid (2*T.h₀) T.h₁ T.q₀ T.q₁ T.rate (interactionError T.h₀ T.h₁)

def Contains (T : Rectangle) (h q : ℝ) :=
  T.h₀ ≤ h ∧ h ≤ T.h₁ ∧ T.q₀ ≤ q ∧ q ≤ T.q₁

variable {T : Rectangle} {h q u r s : ℝ}

theorem Valid.linear (v : T.Valid) (c : T.Contains h q) (P : PairTest β)
    (hw : 2*h ≤ P.o.ω) (unit : r^2+s^2=1) :
    |score (P.left r s) (P.right r s) (P.cross r s)
      h (pop q) (1-pop q) (exp (-T.rate*h))| ≤ 1 := by
  obtain ⟨hl,hr,ql,qr⟩ := c
  have a : 2*T.h₀ ≤ P.o.ω := by linarith only [hl,hw]
  exact (P.responses unit).threshold v.hz hl hr v.hl ql qr v.rate
    (v.low.convert P a unit) (v.high.convert P a unit)

theorem Valid.at_rate (v : T.Valid) (c : T.Contains h q) (hu : T.rate ≤ u)
    (P : PairTest β) (hw : 2*h ≤ P.o.ω) (unit : r^2+s^2=1) :
    |score (P.left r s) (P.right r s) (P.cross r s)
      h (pop q) (1-pop q) (exp (-u*h))| ≤ 1 := by
  have hh := v.hz.trans_le c.1
  have l := v.linear c P hw unit
  have k := v.linear c P.phase hw unit
  rw [P.phase_score] at k
  apply (P.responses unit).tests.attenuate hh _ l k
  rw [abs_of_pos (exp_pos _),abs_of_pos (exp_pos _),exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hu) hh.le

theorem Valid.axes (v : T.Valid) (c : T.Contains h q) (hu : T.rate ≤ u)
    (P : PairTest β) (hw : 2*h ≤ P.o.ω) :
    P.o.corr P.L P.x h (pop q) (1-pop q) (2*√(pop q*(1-pop q))*exp (-u*h)) ^ 2 +
    P.o.corr P.R P.y h (pop q) (1-pop q) (2*√(pop q*(1-pop q))*exp (-u*h)) ^ 2 ≤ 1 := by
  apply pair_square
  intro r s unit
  have b := v.at_rate c hu P hw unit
  rw [P.score_eq (v.hz.trans_le c.1)] at b
  exact b

end Rectangle

structure Cover (cells : List Rectangle) (u : ℝ) : Prop where
  checked : ∀ T ∈ cells, T.Valid ∧ T.rate ≤ u
  covers : ∀ h q : ℝ, 5/3 ≤ h → h ≤ 25 → 1 ≤ q → q ≤ 10 →
    ∃ T ∈ cells, T.Contains h q

theorem Cover.weaken {cells : List Rectangle} {u u' : ℝ} (v : Cover cells u) (hu : u ≤ u') :
    Cover cells u' :=
  ⟨fun T ht => ⟨(v.checked T ht).1,(v.checked T ht).2.trans hu⟩,v.covers⟩

end Mediation.Cell
