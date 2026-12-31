import Mediation.CellLocal

/-! Integrated local remainders for a finite set of knots. The outer
weights each integrate to 1/24, giving (1/15 + 4/24)·21 = 49/10.
This gives a little slack over the constant 5 of the manuscript. -/

noncomputable section
namespace Mediation.Cell
open MeasureTheory Real Set
set_option maxHeartbeats 1800000

def localPrimitive (d t x : ℝ) := 1/15 * part d t * x -
    (part d (t-1)+part d t)*((1-(x-t))^4/24) +
    (part d t + part d (t+1))*((x-t)^4/24)

theorem local_deriv (d t x : ℝ) :
    HasDerivAt (localPrimitive d t) (localError d t x) x := by
  have a := (hasDerivAt_id' x).sub_const t
  convert (((hasDerivAt_id' x).const_mul (1/15 * part d t)).sub
    (((((a.const_sub 1).pow 4).div_const 24)).const_mul (part d (t-1)+part d t))).add
      (((a.pow 4).div_const 24).const_mul (part d t + part d (t+1))) using 1
  · rfl
  unfold localError
  norm_num
  ring

theorem local_integral (d t : ℝ) :
    (∫ x in t..t+1, localError d t x) =
    1/15 * part d t + (part d (t-1)+part d t)/24 + (part d t+part d (t+1))/24 := by
  have c : Continuous (localError d t) := by unfold localError; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => local_deriv d t x)
    (c.intervalIntegrable _ _)]
  unfold localPrimitive
  ring

theorem adjacent {a b : ℤ} (hab : a ≤ b) {F : ℝ → ℝ} (f : Continuous F)
    (u : ℝ) :
    ∑ k ∈ Finset.Ico a b, (∫ x in (knot k+u)..(knot k+u+1), F x) =
      ∫ x in (knot a+u)..(knot b+u), F x := by
  induction b,hab using Int.leInduction with
  | base => simp
  | succ b ab ih =>
    rw [← Finset.insert_Ico_right_eq_Ico_add_one ab,Finset.sum_insert (by simp),add_comm,ih,
      intervalIntegral.integral_add_adjacent_intervals (f.intervalIntegrable _ _)
        (f.intervalIntegrable _ _),knot_next,show knot b+1+u=knot b+u+1 by ring]

theorem sum_part {a b : ℤ} (ha : knot a ≤ -1) (hb : 1 ≤ knot b) (hab : a ≤ b)
    {d u : ℝ} (hd : 0 < d) (hu : |u| ≤ 1) :
    ∑ k ∈ Finset.Ico a b, part d (knot k+u) ≤ 21*d^2 := by
  unfold part
  rw [adjacent hab (major_cont d)]
  exact major_integral hd (by linarith only [ha,(abs_le.mp hu).2])
    (by linarith only [hb,(abs_le.mp hu).1])

theorem exact_cont (d : ℝ) (a b : ℤ) : Continuous (exactSpline d a b) := synth_cont _ _

theorem exact_integral {a b : ℤ} (ha : knot a ≤ -1) (hb : 1 ≤ knot b) (hab : a ≤ b)
    {d : ℝ} (hd : 0 < d) :
    (∫ x in knot a..knot b, |exactSpline d a b x - density d x|) ≤ 49/10*d^2 := by
  have f : Continuous (fun x => |exactSpline d a b x - density d x|) :=
    ((exact_cont _ _ _).sub (density_cont _)).abs
  have e := adjacent hab f 0
  simp only [add_zero] at e
  rw [← e]
  have point (k : ℤ) (hk : k ∈ Finset.Ico a b) :
      (∫ x in knot k..knot k+1, |exactSpline d a b x - density d x|) ≤
        1/15 * part d (knot k) + (part d (knot k-1)+part d (knot k))/24 +
        (part d (knot k)+part d (knot k+1))/24 := by
    have c : Continuous (localError d (knot k)) := by unfold localError; fun_prop
    rw [← local_integral]
    apply intervalIntegral.integral_mono_on (by linarith) (f.intervalIntegrable _ _)
      (c.intervalIntegrable _ _)
    intro x hx
    obtain ⟨l,r⟩ := Finset.mem_Ico.mp hk
    exact exact_local hd l r (by rw [knot_next]; exact hx)
  apply (Finset.sum_le_sum point).trans
  have l := sum_part ha hb hab hd (by norm_num : |(-1:ℝ)| ≤ 1)
  have c := sum_part ha hb hab hd (by norm_num : |(0:ℝ)| ≤ 1)
  have r := sum_part ha hb hab hd (by norm_num : |(1:ℝ)| ≤ 1)
  simp only [add_zero] at c
  simp only [← sub_eq_add_neg] at l
  simp only [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum]
  linarith only [l,c,r]

end Mediation.Cell
