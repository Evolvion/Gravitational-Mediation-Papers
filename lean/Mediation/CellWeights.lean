import Mediation.CellTail

/-! Rounding and the six neighboring coefficients in the larger stencil.
The hypotheses on the weights refer only to a finite coefficient list. -/

noncomputable section
namespace Mediation.Cell
open MeasureTheory Real Set
set_option maxHeartbeats 1500000

theorem synth_lipschitz (s : Finset ℤ) (F G : ℤ → ℝ) :
    (∫ x, |synth s F x - synth s G x|) ≤ ∑ j ∈ s, |F j-G j| := by
  have i : Integrable (fun x => |synth s F x - synth s G x|) :=
    ((synth_int _ _).sub (synth_int _ _)).abs
  have j (k : ℤ) (_ : k ∈ s) :
      Integrable (fun x => cubic (x-knot k) * |F k-G k|) :=
    (cubic_int.comp_sub_right _).mul_const _
  calc
    _ ≤ ∫ x, ∑ k ∈ s, cubic (x-knot k) * |F k-G k| := by
      apply integral_mono i (integrable_finsetSum s j)
      intro x
      simp only [synth,← Finset.sum_sub_distrib,← mul_sub]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul,abs_of_nonneg (cubic_nonneg _)]
    _ = _ := by
      rw [integral_finsetSum s j]
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_mul_const,integral_sub_right_eq_self,cubic_mass,one_mul]

def extended (m : ℤ) (F : ℤ → ℝ) (j : ℤ) := if j ∈ indices m then F j else 0
def stencil (m : ℤ) := halo (lowerKnot m) (upperKnot m)

structure Weights (d : ℝ) (m : ℤ) (F : ℤ → ℝ) : Prop where
  range : Cut d m
  positive : ∀ j ∈ indices m, 0 ≤ F j
  rounding : ∑ j ∈ indices m, |F j - exactWeight d j| ≤ pad

variable {d x : ℝ} {m : ℤ} {F : ℤ → ℝ}

theorem indices_sub (m : ℤ) : indices m ⊆ stencil m := by
  intro j hj
  rw [indices,Finset.mem_Ico] at hj
  rw [stencil,halo,lowerKnot,upperKnot,Finset.mem_Ico]
  omega

theorem extend_eq (m : ℤ) (F : ℤ → ℝ) (x : ℝ) :
    synth (stencil m) (extended m F) x = synth (indices m) F x := by
  unfold synth
  rw [← Finset.sum_subset (indices_sub m)
    (f:=fun j => cubic (x-knot j)*extended m F j) (by
      intro j _ hj
      rw [extended,ite_eq_right hj,mul_zero])]
  apply Finset.sum_congr rfl
  intro j hj
  rw [extended,ite_eq_left hj]

theorem Cut.six (h : Cut d m) : (stencil m \ indices m).card = 6 := by
  rw [Finset.card_sdiff_of_subset (indices_sub m),stencil,halo,lowerKnot,upperKnot,
    indices,Int.card_Ico,Int.card_Ico]
  have := h.size
  omega

theorem Weights.extended_error (w : Weights d m F) :
    ∑ j ∈ stencil m, |extended m F j - exactWeight d j| ≤ 7*pad := by
  rw [← Finset.sum_sdiff (indices_sub m)]
  have l : ∑ j ∈ stencil m \ indices m, |extended m F j - exactWeight d j| ≤
      (stencil m \ indices m).card • pad := by
    apply Finset.sum_le_card_nsmul
    intro j hj
    have e := (Finset.mem_sdiff.mp hj).2
    rw [extended,ite_eq_right e,zero_sub,abs_neg]
    exact w.range.ghost e
  rw [w.range.six,nsmul_eq_mul] at l
  have r : ∑ j ∈ indices m, |extended m F j - exactWeight d j| ≤ pad := by
    apply le_trans _ w.rounding
    apply Finset.sum_le_sum
    intro j hj
    rw [extended,ite_eq_left hj]
  norm_num at l
  linarith only [l,r]

theorem Weights.global_rounding (w : Weights d m F) :
    (∫ x, |synth (indices m) F x - exactSpline d (lowerKnot m) (upperKnot m) x|) ≤
      7*pad := by
  have e := (synth_lipschitz (stencil m) (extended m F) (exactWeight d)).trans w.extended_error
  simp only [extend_eq] at e
  exact e

theorem synth_vanish (F : ℤ → ℝ) (hx : x ∉ window m) : synth (indices m) F x = 0 := by
  unfold synth
  apply Finset.sum_eq_zero
  intro j hj
  rw [indices,Finset.mem_Ico] at hj
  have h : 2 ≤ |x-knot j| := by
    by_contra! p
    have l := knot_mono (show lowerKnot m + 2 ≤ j by unfold lowerKnot; omega)
    have r := knot_mono (show j+2 ≤ upperKnot m by unfold upperKnot; omega)
    rw [knot_two] at l r
    obtain ⟨p,q⟩ := abs_lt.mp p
    exact hx ⟨by linarith only [l,p],by linarith only [r,q]⟩
  rw [cubic_zero h,zero_mul]

end Mediation.Cell
