import Mediation.OffsetTransform
import Mediation.OffsetPolynomial

/-! Factorization of the exact common-offset average. The error charge
from the coefficient table is uniform in frequency, before any choice
between a tail bound and a finite interval bound. -/

noncomputable section
namespace Mediation.Planes.Offset
open MeasureTheory Mediation.Cell Mediation.Overlap Finset
set_option maxHeartbeats 3200000

def axis (t : ℝ) := (t:ℂ)*Complex.I

def unit (t : ℝ) := Complex.exp (axis t)

def attenuation (t : ℝ) := ‖transform (axis t)‖

theorem unit_norm (t : ℝ) : ‖unit t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem unit_add (t s : ℝ) : unit (t+s) = unit t * unit s := by
  simp [unit,axis,add_mul,Complex.exp_add]

theorem unit_pow (t : ℝ) (i : ℕ) : unit t ^ i = unit (i*t) := by
  rw [unit,unit,← Complex.exp_nat_mul,axis,axis]
  push_cast
  ring_nf

theorem attenuation_nonneg (t : ℝ) : 0 ≤ attenuation t := norm_nonneg _

theorem attenuation_le (t : ℝ) : attenuation t ≤ 1 := by
  apply le_trans _ cubic_mass.le
  apply norm_integral_le_of_norm_le cubic_int
  apply Filter.Eventually.of_forall
  intro x
  have he : Complex.exp (axis t*x) = unit (t*x) := by
    rw [unit,axis,axis,Complex.ofReal_mul,mul_right_comm]
  rw [he,norm_mul,unit_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (cubic_nonneg x)]

theorem attenuation_exact (t : ℝ) :
    |t|^4 * attenuation t = ‖1-unit t‖^4 := by
  have hh := congrArg norm (transform_eq (axis t))
  rw [norm_mul,norm_mul,norm_pow,norm_pow,norm_pow,
    show ‖Complex.exp (axis t)‖ = 1 from unit_norm t,one_pow,mul_one] at hh
  have he : ‖axis t‖ = |t| := by simp [axis,Real.norm_eq_abs]
  rw [he] at hh
  exact hh

def discrete (lo hi : ℤ) (A : ℤ → ℝ) (t : ℝ) :=
  ∑ j ∈ Ico lo hi, (A j:ℂ) * unit t ^ (j-lo).toNat

theorem spectrum_norm (n lo hi : ℤ) (A : ℤ → ℝ) (ν : ℝ) :
    ‖spectrum n (Ico lo hi) A ν‖ =
      attenuation (-ν/n) * ‖discrete lo hi A (-ν/n)‖ := by
  let t := -ν/(n:ℝ)
  have he (σ : ℝ) (j : ℤ) (hj : j ∈ Ico lo hi) :
      rot (-ν) (site n j σ) = Complex.exp (axis t*σ) *
        unit (t*knot lo) * unit t ^ (j-lo).toNat := by
    rw [unit_pow,unit,unit,← Complex.exp_add,← Complex.exp_add,
      show ((j-lo).toNat:ℝ) = (j-lo:ℝ) by
        exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (mem_Ico.mp hj).1)]
    unfold rot site axis knot t
    push_cast
    congr 1
    ring
  have hh (σ : ℝ) :
      (cubic σ:ℂ) * ∑ j ∈ Ico lo hi, (A j:ℂ) * rot (-ν) (site n j σ) =
      ((cubic σ:ℂ) * Complex.exp (axis t*σ)) * (unit (t*knot lo) * discrete lo hi A t) := by
    rw [discrete,mul_sum,mul_sum,mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [he _ j hj]
    ring
  rw [spectrum]
  simp_rw [hh]
  rw [integral_mul_const,norm_mul,norm_mul,unit_norm,one_mul]
  rfl

def Rounded (Q : ℕ) (lo hi : ℤ) (A : ℤ → ℝ) (X : ℤ → ℤ) : Prop :=
  ∀ j ∈ Ico lo hi, |A j - (X j:ℝ)/Q| ≤ 1/(Q:ℝ)

variable {Q : ℕ} {lo hi n : ℤ} {A : ℤ → ℝ} {X : ℤ → ℤ}

theorem discrete_error (h : Rounded Q lo hi A X) (t : ℝ) :
    ‖discrete lo hi A t - series (sample lo hi X) (unit t) / Q‖ ≤
      ((sample lo hi X).length:ℝ) / Q := by
  rw [discrete,sample_eq,sum_div,← sum_sub_distrib]
  have he : ((sample lo hi X).length:ℝ) / Q =
      ∑ _j ∈ Ico lo hi, 1/(Q:ℝ) := by simp [sample,Int.card_Ico,div_eq_mul_inv]
  rw [he]
  apply norm_sum_le_of_le
  intro j hj
  rw [← div_mul_eq_mul_div,← sub_mul,norm_mul,norm_pow,unit_norm,one_pow,mul_one]
  have hh : (A j:ℂ) - (X j:ℂ) / Q = ((A j - (X j:ℝ)/Q:ℝ):ℂ) := by push_cast; rfl
  rw [hh,Complex.norm_real,Real.norm_eq_abs]
  exact h _ hj

theorem spectrum_rounded (h : Rounded Q lo hi A X) (n : ℤ) (ν : ℝ) :
    ‖spectrum n (Ico lo hi) A ν‖ ≤
      (attenuation (-ν/n) * ‖series (sample lo hi X) (unit (-ν/n))‖ +
        (sample lo hi X).length) / (Q:ℝ) := by
  rw [spectrum_norm,add_div]
  have he := (norm_le_norm_sub_add (discrete lo hi A (-ν/n))
    (series (sample lo hi X) (unit (-ν/n)) / Q)).trans
      (add_le_add_left (discrete_error h _) _)
  apply (mul_le_mul_of_nonneg_left he (attenuation_nonneg _)).trans
  rw [mul_add,norm_div,Complex.norm_natCast,add_comm,mul_div_assoc]
  apply add_le_add_right
  exact mul_le_of_le_one_left (by positivity) (attenuation_le _)

end Mediation.Planes.Offset
