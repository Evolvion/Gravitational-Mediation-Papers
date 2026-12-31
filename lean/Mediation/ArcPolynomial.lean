import Mediation.ArcScaling

/-! A successful integer check controls every finite harmonic test
simultaneously, on a complete interval of inclinations. -/

noncomputable section
namespace Mediation.ArcPoly
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

variable {g : Mesh} {y : ℝ} {T : Finset ℕ} {X Y : Pattern}

theorem budget_models (h : Valid g) (hy : 0 ≤ y) (b : Bool) :
    Models y (budget g b)
      (multiplier g y * price h b (support g) (forbidden g y b)) := by
  rw [budget,price,mul_add,Finset.mul_sum]
  apply Models.add
  · apply ((constant _ _).mul (diagonal_models h hy b)).change
    rw [Int.cast_mul,Int.cast_natCast,gamma,multiplier]
    have := unit_pos
    field_simp
  apply total_models
  intro m _
  rw [retained,Finset.mul_sum]
  apply total_models
  intro j hj
  split
  · rename_i hm
    exact correction_models h hy b hm (by omega)
  simpa only [mul_zero] using zero_models y

def other (g : Mesh) (y : ℝ) : Pattern := if g.mixed then forbidden g y true else 0

theorem certificate_models (h : Valid g) (hy : 0 ≤ y) :
    Models y (certificate g)
      (-(multiplier g y * (price h false (support g) (forbidden g y false) +
        price h true (support g) (other g y)))) := by
  rw [certificate,mul_add]
  apply Models.neg
  apply (budget_models h hy false).add
  cases hm : g.mixed with
  | false =>
    simp [other,hm,price,amplitude,retained,row]
    exact zero_models y
  | true => simpa only [other,hm,ite_true] using budget_models h hy true

theorem certificate_bound (h : Valid g) (ha : accepted g = true) (hy : 0 ≤ y)
    (hx : admissible g.p T X) (hw : admissible g.p T Y)
    (hz : orthogonal T X (axisOf (direction h hy))) (hs : g.mixed = false → X = Y) :
    interaction (distance g) T X Y ≤ lambda := by
  have hh := (certificate_models h hy).positive hy (n := 2*(g.L+g.K)+1) ha
  have hp := neg_pos.mp hh
  have he := neg_of_mul_neg_right hp (multiplier_pos h hy).le
  have ho : graded (support g) (other g y) := by
    rw [other]
    split
    · exact forbidden_graded _ _ _ _
    simp [graded]
  have hw' : evenSlots (support g) (other g y) := by
    rw [other]
    split
    · exact forbidden_even _ _ _ _
    simp [evenSlots]
  exact score_test h hx.2.1 hw.2.1 hx.2.2 hw.2.2 (forbidden_graded _ _ _ _) ho
    (forbidden_even _ _ _ _) hw' he (cancel_pair h hy hx hw hz hs (support g))

end Mediation.ArcPoly
