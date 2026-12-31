import Mediation.BandEvidence
import Mediation.BandBox

/-! Reusing a stronger corner requires three monotonicities.
No equality between distinct parameter values is assumed. -/

noncomputable section
namespace Mediation.Band
open Mediation.Cell Mediation.Planes
open Real

variable {b : Box} {p : Line} {q : ℚ} {x a d f g : Evidence}

theorem weaken {ω ω' h n q v I I' : ℝ} {m : ℤ} {F : ℤ → ℝ}
    (c : Checked ω h n m F q v I) (hw : ω ≤ ω') (hi : I' ≤ I) :
    Checked ω' h n m F q v I' := by
  intro α i j T ht r s hs
  apply (c T (hw.trans ht) r s hs).trans
  unfold margin
  linarith only [hi]

theorem use_corner (hl : 0 < b.l) (hr : 0 < b.r) (hk : compatible b p q x = true) :
    p.Valid ∧ |boost b.l b.r * exp (-(rate:ℝ)*p.h)| ≤ 1 ∧
    Checked (2*b.z) p.h p.rule.n p.rule.m p.rule.F q
      (boost b.l b.r * exp (-(rate:ℝ)*p.h)) (interactionError b.z b.y) := by
  rw [compatible,decide_eq_true_eq] at hk
  obtain ⟨he,hn,hm,hq,hb,hw,hi⟩ := hk
  have he' : x.c.line = p := by
    cases p
    have eq (a : Line) : a = ⟨a.h,a.n,a.m⟩ := rfl
    rw [eq x.c.line,he,hn,hm]
  subst p q
  have hx := x.valid
  rw [Bool.and_eq_true] at hx
  obtain ⟨hc,ht⟩ := hx
  have hh := Line.valid hc
  have hs : boost b.l b.r ^ 2 ≤ (x.c.boost:ℝ) :=
    (Box.bonus_sq hl hr).ge.trans (Rat.cast_le.mpr hb)
  have hc' := Corner.checked hh hs (by unfold boost;positivity) ht
  refine ⟨hh,hc'.1,?_⟩
  apply weaken hc'.2
  · simpa only [Rat.cast_mul,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hw
  rw [← Box.loss_eq]
  exact Rat.cast_le.mpr hi

theorem use_edge (hl : 0 < b.l) (hr : 0 < b.r) (ha : compatible b p b.l a = true)
    (hd : compatible b p b.r d = true) :
    p.rule.Valid (2*b.z) p.h b.l b.r rate (interactionError b.z b.y) := by
  obtain ⟨h,hv,hh⟩ := use_corner hl hr ha
  exact ⟨by change 0 < (p.n:ℤ);exact_mod_cast h.npos,h.weights,hv,hh,(use_corner hl hr hd).2.2⟩

theorem linked (a d f g : Evidence) (h : link b a d f g = true) : b.Closed := by
  simp only [link,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hz,_,hl,hr⟩,ha⟩,hd⟩,hf⟩,hg⟩ := h
  let T : Rectangle := ⟨b.z,b.y,b.l,b.r,rate,
    ({a.c.line with h := b.z} : Line).rule,({f.c.line with h := b.y} : Line).rule⟩
  have ht : T.Valid :=
    ⟨Rat.cast_pos.mpr hz,Rat.cast_pos.mpr hl,by change (0:ℝ) ≤ rate;norm_num [rate],
      use_edge hl (hl.trans hr) ha hd,use_edge hl (hl.trans hr) hf hg⟩
  exact ⟨_,Partition.leaf T ht (by change (rate:ℝ) ≤ 0.148;norm_num [rate])⟩

end Mediation.Band
