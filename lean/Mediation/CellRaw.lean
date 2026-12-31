import Mediation.CellReverse
import Mediation.PlaneUnequal

/-! Compact-threshold bridge to the raw two-path law. The unresolved
input is a finite list of rectangles with the cutoff, finite weight
errors and the two-axis quadrature bounds specified by Cover. -/

noncomputable section
namespace Mediation.Cell
open scoped Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory Matrix Mediation.Field Mediation.Overlap
open Mediation.Twin Mediation.Ridge Mediation.Planes
set_option maxHeartbeats 2600000

variable {β : Type} [Fintype β] [DecidableEq β]

def PairTest.normSq (P : PairTest β) (h a b v : ℝ) :=
  P.o.corr P.L P.x h a b (2*√(a*b)*v)^2 + P.o.corr P.R P.y h a b (2*√(a*b)*v)^2

theorem PairTest.norm_reverse (P : PairTest β) (h a b v : ℝ) :
    P.reverse.normSq h b a v = P.normSq h a b v := by
  simp only [PairTest.reverse,normSq,mul_comm b a,reverse_corr _ _ (hermitian P.hl),
    reverse_corr _ _ (hermitian P.hr)]

def HalfAveraged (h ω v : ℝ) : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (P : PairTest α), ω ≤ P.o.ω →
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 → ∀ r s : ℝ, r^2+s^2=1 →
    |score (P.left r s) (P.right r s) (P.cross r s) h a b v| ≤ 1

theorem average_iff_axes {h ω v : ℝ} (hh : 0 < h) :
    HalfAveraged h ω v ↔ TwoAxis h ω v := by
  constructor
  · intro test α i j o hw a b ha hb sum L R hl hr x y ho
    let P : PairTest α := ⟨o,L,R,hl,hr,x,y,ho⟩
    apply pair_square
    intro r s unit
    have e := test P hw a b ha hb sum r s unit
    rw [P.score_eq hh] at e
    exact e
  · intro axes α i j P hw a b ha hb sum r s unit
    have e := axes P.o hw a b ha hb sum P.L P.R P.hl P.hr P.x P.y P.orthogonal
    rw [P.score_eq hh]
    generalize P.o.corr P.L P.x h a b (2*√(a*b)*v) = X at e ⊢
    generalize P.o.corr P.R P.y h a b (2*√(a*b)*v) = Y at e ⊢
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs]
    linear_combination e + (X^2+Y^2)*unit + sq_nonneg (r*Y-s*X)

theorem raw_half {C D : ℝ} (hc : 1 ≤ C) (hd : 0 ≤ D) (r : Mediation.Overlap.Run)
    (hh : 0 < scaleH r.loc C)
    (test : HalfAveraged (scaleH r.loc C) (2*scaleH r.loc C) (exp (-decayD r.loc D))) :
    |Mediation.Overlap.score r C D| ≤ 2 :=
  raw_axes hc hd r hh ((average_iff_axes hh).mp test)

namespace Cover

variable {cells : List Rectangle} {u h a b C D : ℝ}

theorem ordered (w : Cover cells u) (lo : 5/3 ≤ h) (hi : h ≤ 25)
    (P : PairTest β) (hw : 2*h ≤ P.o.ω) (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b=1)
    (order : b ≤ a) (mass : 0.04 < 4*a*b) : P.normSq h a b (exp (-u*h)) ≤ 1 := by
  obtain ⟨q,ql,qr,qa,qb⟩ := ordered_population ha hb sum order mass
  obtain ⟨T,ht,t⟩ := w.covers h q lo hi ql qr
  obtain ⟨valid,rate⟩ := w.checked T ht
  have e := valid.axes t rate P hw
  rw [qb,qa] at e
  exact e

theorem axes (w : Cover cells u) (hu : 0.1475 ≤ u) (lo : 5/3 ≤ h) (hi : h ≤ 25) :
    TwoAxis h (2*h) (exp (-u*h)) := by
  intro α i j o hw a b ha hb sum L R hl hr x y ho
  let P : PairTest α := ⟨o,L,R,hl,hr,x,y,ho⟩
  change P.normSq h a b (exp (-u*h)) ≤ 1
  rcases le_or_gt (4*a*b) 0.04 with m|m
  · let Q : Mixture := ⟨h,a,b,by linarith only [lo],ha,hb,sum⟩
    exact o.det_test Q hw (Q.unequal lo hu m) hl hr ho
  rcases le_total b a with order|order
  · exact w.ordered lo hi P hw ha hb sum order m
  rw [← P.norm_reverse]
  exact w.ordered lo hi P.reverse hw hb ha (by linarith only [sum]) order
    (by linarith only [m])

theorem averaged (w : Cover cells u) (hu : 0.1475 ≤ u) (lo : 5/3 ≤ h) (hi : h ≤ 25) :
    HalfAveraged h (2*h) (exp (-u*h)) :=
  (average_iff_axes (by linarith only [lo])).mpr (w.axes hu lo hi)

theorem raw (w : Cover cells u) (hu : 0.1475 ≤ u) (hc : 1 ≤ C) (hd : u ≤ C*D)
    (r : Mediation.Overlap.Run) (lo : 5/3 ≤ scaleH r.loc C) (hi : scaleH r.loc C ≤ 25) :
    |Mediation.Overlap.score r C D| ≤ 2 := by
  have pc := zero_lt_one.trans_le hc
  have pd : 0 ≤ D := by
    by_contra! h
    linarith only [hu,hd,mul_neg_of_pos_of_neg pc h]
  apply raw_half hc pd r (by linarith only [lo])
  rw [scale_decay pc,← neg_mul]
  exact (w.weaken hd).averaged (hu.trans hd) lo hi

/-- The ceiling at the paper's stated rate on the whole compact part,
conditional only on the finite cover with valid quadrature checks. -/
theorem raw_middle (w : Cover cells 0.148) (hc : 1 ≤ C) (hd : C*D = 0.148)
    (r : Mediation.Overlap.Run) (lo : 5/3 ≤ scaleH r.loc C) (hi : scaleH r.loc C ≤ 25) :
    |Mediation.Overlap.score r C D| ≤ 2 :=
  w.raw (by norm_num) hc hd.ge r lo hi

end Cover

end Mediation.Cell
