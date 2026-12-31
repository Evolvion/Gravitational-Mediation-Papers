import Mediation.Geometry
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-! Paper II, Appendix E. Norm control for the quarter-step
exponential in the six-coordinate sup norm. We use a geometric ratio of
one half after order two. This avoids any trace-norm assumption. -/

noncomputable section
namespace Mediation.Circuit
open NormedSpace
set_option maxHeartbeats 1300000
abbrev V := Fin 6 → ℝ
abbrev Op := V →L[ℝ] V

def taylor (A : Op) (n : ℕ) : Op :=
  ∑ j ∈ Finset.range n, ((j.factorial : ℝ)⁻¹) • A^j

theorem majorant (n : ℕ) (hn : 2 ≤ n) (m : ℕ) :
    (5/4 : ℝ)^(m+n) / ((m+n).factorial : ℝ) ≤
      ((5/4)^n / (n.factorial : ℝ)) * (1/2)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, pow_succ, Nat.factorial_succ]
    push_cast
    rw [show (1/2 : ℝ)^(m+1) = (1/2)^m * (1/2) by ring, ← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (show (0:ℝ) ≤ 1/2 by norm_num))
    have h : (5:ℝ)/4 ≤ (m+n+1 : ℝ) * (1/2) := by
      have : (2:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hfac : (0:ℝ) < (m+n).factorial := by positivity
    field_simp
    linarith only [h]

theorem exp_tail {A : Op} (hA : ‖A‖ ≤ 5/4) {n : ℕ} (hn : 2 ≤ n) :
    ‖exp A - taylor A n‖ ≤ ((5/4 : ℝ)^n / (n.factorial : ℝ)) * 2 := by
  have H := (hasSum_nat_add_iff' n).mpr (exp_series_hasSum_exp' (𝕂:=ℝ) A)
  refine H.norm_le_of_bounded (hasSum_geometric_two.mul_left _) ?_
  intro m
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply le_trans _ (majorant n hn m)
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    ((norm_pow_le A (m+n)).trans (pow_le_pow_left₀ (norm_nonneg A) hA _)) (by positivity)

theorem quarter_error {A : Op} (hA : ‖A‖ ≤ 5/4) :
    ‖exp A - taylor A 41‖ ≤ (1:ℝ)/10^44 := by
  apply (exp_tail hA (n:=41) (by decide)).trans
  norm_num [Nat.factorial]

theorem quarter_norm {A : Op} (hA : ‖A‖ ≤ 5/4) :
    ‖exp A‖ ≤ 4 := by
  have tail := exp_tail hA (n:=2) le_rfl
  have two : taylor A 2 = 1 + A := by
    simp [taylor, Finset.sum_range_succ]
  rw [two] at tail
  norm_num [Nat.factorial] at tail
  have h := norm_add_le (1:Op) A
  rw [norm_one] at h
  linarith only [tail, hA, h, norm_le_norm_sub_add (exp A) (1+A)]

theorem polynomial_norm {A : Op} (hA : ‖A‖ ≤ 5/4) :
    ‖taylor A 41‖ ≤ 5 := by
  have h := quarter_error hA
  rw [norm_sub_rev] at h
  linarith only [quarter_norm hA,h,norm_le_norm_sub_add (taylor A 41) (exp A)]

end Mediation.Circuit
