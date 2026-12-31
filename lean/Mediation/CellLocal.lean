import Mediation.CellStencil

/-! Local spline error in a unit cell. Each of the two outer
coefficients uses two adjacent cells. Each inner coefficient uses just
the current cell. -/

noncomputable section
namespace Mediation.Cell
open MeasureTheory Real Set
set_option maxHeartbeats 2300000

def part (d t : ℝ) := ∫ x in t..t+1, major d x

theorem part_nonneg {d : ℝ} (hd : 0 < d) (t : ℝ) : 0 ≤ part d t :=
  intervalIntegral.integral_nonneg (by linarith) (fun x _ => major_nonneg hd x)

theorem part_add (d t : ℝ) :
    (∫ x in t..t+2, major d x) = part d t + part d (t+1) := by
  unfold part
  rw [intervalIntegral.integral_add_adjacent_intervals ((major_cont d).intervalIntegrable _ _)
    ((major_cont d).intervalIntegrable _ _),show t+1+1=t+2 by ring]

theorem corrected_inner {d c x t : ℝ} (hd : 0 < d)
    (hc : c ∈ Icc t (t+1)) (hx : x ∈ Icc t (t+1)) :
    |corrected d c - expansion d c x| ≤ 1/15 * part d t := by
  apply corrected_bound hd (by norm_num) hc hx
  intro u hu
  exact peano_inner (by linarith only [local_difference hc hu])

theorem corrected_outer {d c x t : ℝ} (hd : 0 < d)
    (hc : c ∈ Icc t (t+2)) (hx : x ∈ Icc t (t+2)) :
    |corrected d c - expansion d c x| ≤ part d t + part d (t+1) := by
  rw [← part_add,← one_mul (∫ u in t..t+2, major d u)]
  apply corrected_bound hd (by norm_num) hc hx
  intro u hu
  exact peano_outer (by linarith only [local_difference hc hu])

theorem stencil_bound {A B C D a b c e p q r s U V W : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (unit : q+r ≤ 1) (v : 0 ≤ V)
    (ha : |A-a| ≤ U) (hb : |B-b| ≤ V) (hc : |C-c| ≤ V) (he : |D-e| ≤ W) :
    |(p*A+q*B+r*C+s*D) - (p*a+q*b+r*c+s*e)| ≤ V + U*p + W*s := by
  have t := mul_le_mul_of_nonneg_right unit v
  obtain ⟨a₁,a₂⟩ := abs_le.mp ha
  obtain ⟨b₁,b₂⟩ := abs_le.mp hb
  obtain ⟨c₁,c₂⟩ := abs_le.mp hc
  obtain ⟨e₁,e₂⟩ := abs_le.mp he
  apply abs_le.mpr
  constructor
  · linarith only [t,mul_le_mul_of_nonneg_left a₁ hp,mul_le_mul_of_nonneg_left b₁ hq,
      mul_le_mul_of_nonneg_left c₁ hr,mul_le_mul_of_nonneg_left e₁ hs]
  · linarith only [t,mul_le_mul_of_nonneg_left a₂ hp,mul_le_mul_of_nonneg_left b₂ hq,
      mul_le_mul_of_nonneg_left c₂ hr,mul_le_mul_of_nonneg_left e₂ hs]

def localError (d t x : ℝ) := 1/15 * part d t +
    (part d (t-1)+part d t)*((1-(x-t))^3/6) +
    (part d t + part d (t+1))*((x-t)^3/6)

theorem exact_local {d x : ℝ} {a b k : ℤ} (hd : 0 < d) (ha : a ≤ k) (hb : k < b)
    (hx : x ∈ Icc (knot k) (knot (k+1))) :
    |exactSpline d a b x - density d x| ≤ localError d (knot k) x := by
  rw [exactSpline,synth_local ha hb hx]
  simp only [exactWeight,knot_prev,knot_next,knot_two]
  rw [knot_next] at hx
  let t := knot k
  have hu : x-t ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hx.1,by dsimp [t]; linarith only [hx.2]⟩
  have l := corrected_outer (c:=t-1) (t:=t-1) (x:=x) hd
    ⟨le_rfl,by linarith⟩
    ⟨by dsimp [t]; linarith only [hx.1],by dsimp [t]; linarith only [hx.2]⟩
  rw [sub_add_cancel] at l
  have m := corrected_inner hd (left_mem_Icc.mpr (by linarith : t ≤ t+1)) hx
  have n := corrected_inner hd (right_mem_Icc.mpr (by linarith : t ≤ t+1)) hx
  have r := corrected_outer (c:=t+2) (t:=t) (x:=x) hd
    ⟨by linarith,le_rfl⟩ ⟨hx.1,by dsimp [t]; linarith only [hx.2]⟩
  have unit : cubic (x-t)+cubic (x-t-1) ≤ 1 := by
    linarith only [cubic_unity hu,cubic_nonneg (x-t-2),cubic_nonneg (x-t+1)]
  have e := stencil_bound (cubic_nonneg (x-t+1)) (cubic_nonneg _) (cubic_nonneg _)
    (cubic_nonneg (x-t-2)) unit (mul_nonneg (by norm_num) (part_nonneg hd t)) l m n r
  rw [reproduce d hu (by ring : t=x-(x-t)),cubic_left hu,cubic_right hu] at e
  rw [cubic_left hu,cubic_right hu]
  exact e

end Mediation.Cell
