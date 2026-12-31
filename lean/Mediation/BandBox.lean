import Mediation.BandTree
import Mediation.BandCorner
import Mediation.CellPartition

/-! Each successful leaf provides two certified edge rules, hence a
rectangle of the compact partition. -/

noncomputable section
namespace Mediation.Band
open Mediation.Cell Mediation.Planes
open Real

namespace Box
variable {b : Box} {p : Line} {w : Recipe} {e : Edge} {cap : ℕ}

theorem bonus_sq (hl : 0 < b.l) (hr : 0 < b.r) :
    (b.bonus:ℝ) = Cell.boost b.l b.r ^ 2 := by
  rw [bonus,Cell.boost,div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  push_cast
  ring

theorem loss_eq (b : Box) : (b.loss:ℝ) = interactionError b.z b.y := by
  rw [loss,interactionError]
  push_cast
  rfl

theorem test_valid (hl : 0 < b.l) (hr : 0 < b.r) (ht : b.test p cap e = true) :
    p.rule.Valid (2*b.z) p.h b.l b.r rate (interactionError b.z b.y) := by
  simp only [test,Bool.and_eq_true] at ht
  have hp := Line.valid ht.1.1
  have hb : 0 < Cell.boost b.l b.r := by unfold Cell.boost; positivity
  have a := Corner.checked (c := b.corner p b.l) hp (bonus_sq hl hr).ge hb ht.1.2
  have d := Corner.checked (c := b.corner p b.r) hp (bonus_sq hl hr).ge hb ht.2
  simp only [corner,Corner.transmission,Rat.cast_mul,Rat.cast_ofNat,loss_eq] at a d
  exact ⟨by change 0 < (p.n:ℤ);exact_mod_cast hp.npos,hp.weights,a.1,a.2,d.2⟩

def rectangle (b : Box) (w : Recipe) : Rectangle :=
  ⟨b.z,b.y,b.l,b.r,rate,(Line.mk b.z w.n w.low.m).rule,(Line.mk b.y w.n w.high.m).rule⟩

theorem verified (h : b.verify w = true) : (b.rectangle w).Valid := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hz,_,hl,hr⟩,a⟩,d⟩ := h
  exact ⟨Rat.cast_pos.mpr hz,Rat.cast_pos.mpr hl,by change (0:ℝ) ≤ rate;norm_num [rate],
    test_valid hl (hl.trans hr) a,test_valid hl (hl.trans hr) d⟩

def Closed (b : Box) :=
  ∃ cells : List Rectangle, Partition 0.148 b.z b.y b.l b.r cells

theorem close (h : b.verify w = true) : b.Closed :=
  ⟨_,Partition.leaf _ (verified h) (by change (rate:ℝ) ≤ 0.148;norm_num [rate])⟩

theorem along_h {x : ℚ} (hl : Closed {b with y := x}) (hr : Closed {b with z := x}) :
    b.Closed := by
  obtain ⟨_,a⟩ := hl
  obtain ⟨_,d⟩ := hr
  exact ⟨_,a.interaction d⟩

theorem along_q {x : ℚ} (hl : Closed {b with r := x}) (hr : Closed {b with l := x}) :
    b.Closed := by
  obtain ⟨_,a⟩ := hl
  obtain ⟨_,d⟩ := hr
  exact ⟨_,a.population d⟩

end Box

theorem Tree.sound {t : Tree} {b : Box} (h : t.verify b = true) : b.Closed := by
  induction t generalizing b with
  | leaf w => exact Box.close h
  | splitH x a c ha hc =>
    rw [Tree.verify,Bool.and_eq_true] at h
    exact Box.along_h (x := x) (ha h.1) (hc h.2)
  | splitQ x a c ha hc =>
    rw [Tree.verify,Bool.and_eq_true] at h
    exact Box.along_q (x := x) (ha h.1) (hc h.2)

end Mediation.Band
