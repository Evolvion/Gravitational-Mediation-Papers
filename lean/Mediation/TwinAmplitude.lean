import Mediation.TwinProfile

/-! Symmetric amplitudes for two copies of Alice. Both marginal
populations are exact. The two off-diagonal terms add up to the
fidelity already bounded using the displaced Gaussian densities. -/

noncomputable section
namespace Mediation.Twin
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000

namespace Model
variable (s : Model)


def amp (i j : Bool) (q : ℝ) :=
  if i=j then √(s.f (q-s.x i) * (1-s.ratio q (!i))/s.a i)
  else √(s.f (q-s.x i)*s.f (q-s.x j)/s.base q)

def factor (i j : Bool) (t : ℝ) := s.amp i j (t+s.x i)

def prob (i j : Bool) (t : ℝ) :=
  if i=j then 1-s.ratio (t+s.x i) (!i) else s.ratio (t+s.x i) j

theorem amp_symm (i j : Bool) (q : ℝ) : s.amp i j q = s.amp j i q := by
  by_cases h : i=j
  · rw [h]
  · simp only [amp,ite_eq_right h,ite_eq_right (Ne.symm h),mul_comm]

theorem amp_cont (i j : Bool) : Continuous (s.amp i j) := by
  have hh (k : Bool) : Continuous (fun q => s.f (q-s.x k)) :=
    s.f_cont.comp (continuous_id'.sub continuous_const)
  unfold amp
  split
  · exact (((hh i).mul (continuous_const.sub (s.ratio_cont (!i)))).div_const _).sqrt
  · exact (((hh i).mul (hh j)).div s.base_cont (fun q => (s.base_pos q).ne')).sqrt

theorem factor_cont (i j : Bool) : Continuous (s.factor i j) :=
  (s.amp_cont i j).comp (continuous_id'.add continuous_const)

theorem factor_nonneg (i j : Bool) (t : ℝ) : 0 ≤ s.factor i j t := by
  unfold factor amp
  split <;> exact sqrt_nonneg _

theorem prob_nonneg (i j : Bool) (t : ℝ) : 0 ≤ s.prob i j t := by
  unfold prob
  split
  · exact sub_nonneg.mpr (s.ratio_bounds _ _).2
  · exact (s.ratio_bounds _ _).1

theorem prob_sum (i : Bool) (t : ℝ) : s.prob i false t + s.prob i true t = 1 := by
  cases i <;> simp [prob]

theorem factor_sq (i j : Bool) (t : ℝ) :
    s.a j * (s.factor i j t)^2 = s.f t * s.prob i j t := by
  unfold factor amp prob
  split
  next hij =>
    subst j
    rw [add_sub_cancel_right]
    rcases (s.ha i).eq_or_lt with hi|hi
    · rw [← hi,zero_mul,s.zero_ratio hi.symm,sub_self,mul_zero]
    · rw [sq_sqrt (div_nonneg (mul_nonneg (s.f_pos _).le
        (sub_nonneg.mpr (s.ratio_bounds _ _).2)) hi.le),mul_div_cancel₀ _ hi.ne']
  · rw [add_sub_cancel_right,sq_sqrt (div_nonneg (mul_nonneg
      (s.f_pos _).le (s.f_pos _).le) (s.base_pos _).le),ratio,mass]
    ring

theorem row (i : Bool) (t : ℝ) :
    s.a false * (s.factor i false t)^2 + s.a true * (s.factor i true t)^2 = s.f t := by
  rw [s.factor_sq,s.factor_sq,← mul_add,s.prob_sum,mul_one]

theorem pair_amp (i k j : Bool) (t : ℝ) :
    s.a j * s.factor i j t * s.factor k j t = s.f t * √(s.prob i j t * s.prob k j t) := by
  have hp := mul_nonneg (s.prob_nonneg i j t) (s.prob_nonneg k j t)
  have he : (s.a j * s.factor i j t * s.factor k j t)^2 =
      (s.f t * √(s.prob i j t * s.prob k j t))^2 := by
    rw [mul_pow (s.f t),sq_sqrt hp]
    have hh := congrArg₂ (· * ·) (s.factor_sq i j t) (s.factor_sq k j t)
    linarith only [hh]
  exact (sq_eq_sq₀ (mul_nonneg (mul_nonneg (s.ha _) (s.factor_nonneg _ _ _))
    (s.factor_nonneg _ _ _)) (mul_nonneg (s.f_pos _).le (sqrt_nonneg _))).mp he

theorem overlap (i k : Bool) (t : ℝ) :
    s.a false * s.factor i false t * s.factor k false t +
      s.a true * s.factor i true t * s.factor k true t =
        s.f t * (if i=k then 1 else s.fusion t) := by
  by_cases he : i=k
  · subst k
    rw [ite_eq_left rfl,mul_one,← s.row i t]
    ring
  · rw [s.pair_amp,s.pair_amp,← mul_add,ite_eq_right he]
    cases i <;> cases k <;> simp_all only [prob,fusion,F,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,mul_comm,not_true_eq_false]

theorem factor_le (i j : Bool) (t : ℝ) : s.a j * (s.factor i j t)^2 ≤ s.f t := by
  have ha (k : Bool) := mul_nonneg (s.ha k) (sq_nonneg (s.factor i k t))
  cases j <;> linarith only [s.row i t,ha true,ha false]

end Model
end Mediation.Twin
