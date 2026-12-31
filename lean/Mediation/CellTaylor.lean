import Mediation.CellJet

/-! A Taylor formula for the corrected midpoint coefficient. The
cancellation of the derivative terms is checked before integration. -/

noncomputable section
namespace Mediation.Cell
open MeasureTheory Real Set
set_option maxHeartbeats 1800000

def corrected (d c : ℝ) := density d c - secondD d c / 6
def peano (w : ℝ) := (w^3-w)/6
def expansion (d c x : ℝ) := density d x + (c-x)*firstD d x +
  ((c-x)^2/2-1/6)*secondD d x + peano (c-x)*thirdD d x

theorem peano_inner {w : ℝ} (h : |w| ≤ 1) : |peano w| ≤ 1/15 := by
  have p := abs_nonneg w
  have l : |w|^3 - |w| ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p h 2) p]
  have r : 2/5 ≥ |w| - |w|^3 := by
    linarith only [mul_nonneg (sq_nonneg (|w|-4/7)) (show 0 ≤ |w|+8/7 by positivity),h]
  unfold peano
  rcases le_total 0 w with a|a
  · rw [abs_of_nonneg a] at l r
    exact abs_le.mpr ⟨by linarith only [r],by linarith only [l]⟩
  · rw [abs_of_nonpos a] at l r
    exact abs_le.mpr ⟨by linarith only [l],by linarith only [r]⟩

theorem peano_outer {w : ℝ} (h : |w| ≤ 2) : |peano w| ≤ 1 := by
  have q : |w^2-1| ≤ 3 := by
    have e := pow_le_pow_left₀ (abs_nonneg w) h 2
    rw [sq_abs] at e
    exact abs_le.mpr ⟨by linarith only [sq_nonneg w],by linarith only [e]⟩
  rw [peano,show w^3-w=w*(w^2-1) by ring,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6)]
  linarith only [mul_le_mul h q (abs_nonneg _) (by norm_num)]

theorem expansion_deriv (d c x : ℝ) :
    HasDerivAt (expansion d c) (peano (c-x)*fourthD d x) x := by
  have a := (hasDerivAt_id' x).const_sub c
  have b := ((a.pow 2).div_const 2).sub_const (1/6)
  have e := ((a.pow 3).sub a).div_const 6
  convert (((density_deriv d x).add (a.mul (first_deriv d x))).add
    (b.mul (second_deriv d x))).add (e.mul (third_deriv d x)) using 1
  · rfl
  unfold peano
  norm_num
  ring

theorem expansion_at (d c : ℝ) : expansion d c c = corrected d c := by
  unfold expansion corrected peano
  ring

theorem expansion_bound {d a b c K : ℝ} (hd : 0 < d) (hk : 0 ≤ K)
    (bound : ∀ t ∈ Icc a b, |peano (c-t)| ≤ K)
    {x y : ℝ} (ha : a ≤ x) (hxy : x ≤ y) (hb : y ≤ b) :
    |expansion d c y - expansion d c x| ≤ K * ∫ t in a..b, major d t := by
  have f : Continuous (fun t => peano (c-t)*fourthD d t) := by
    unfold peano fourthD density; fun_prop
  have g : Continuous (fun t => K*major d t) := (major_cont d).const_mul _
  have e : (∫ t in x..y, peano (c-t)*fourthD d t) = expansion d c y - expansion d c x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => expansion_deriv d c t)
      (f.intervalIntegrable _ _)
  rw [← e,← intervalIntegral.integral_const_mul]
  apply (intervalIntegral.abs_integral_le_integral_abs hxy).trans
  apply le_trans _ (intervalIntegral.integral_mono_interval ha hxy hb
    (Filter.Eventually.of_forall (fun t => mul_nonneg hk (major_nonneg hd t)))
    (g.intervalIntegrable _ _))
  apply intervalIntegral.integral_mono_on hxy (f.abs.intervalIntegrable _ _)
    (g.intervalIntegrable _ _)
  intro t ht
  rw [abs_mul]
  exact mul_le_mul (bound t ⟨ha.trans ht.1,ht.2.trans hb⟩) (fourth_major hd t) (abs_nonneg _) hk

theorem corrected_bound {d a b c x K : ℝ} (hd : 0 < d) (hk : 0 ≤ K)
    (hc : c ∈ Icc a b) (hx : x ∈ Icc a b) (bound : ∀ t ∈ Icc a b, |peano (c-t)| ≤ K) :
    |corrected d c - expansion d c x| ≤ K * ∫ t in a..b, major d t := by
  rw [← expansion_at]
  rcases le_total x c with h|h
  · exact expansion_bound hd hk bound hx.1 h hc.2
  · rw [abs_sub_comm]
    exact expansion_bound hd hk bound hc.1 h hx.2

theorem local_difference {a b c t : ℝ} (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) :
    |c-t| ≤ b-a := abs_le.mpr ⟨by linarith only [hc.1,ht.2],by linarith only [hc.2,ht.1]⟩

end Mediation.Cell
