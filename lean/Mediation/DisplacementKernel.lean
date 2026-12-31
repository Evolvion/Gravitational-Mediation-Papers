import Mediation.DisplacementLadder

/-! The exact overlap series of two displaced number states. Translation
changes only scalar Gaussian and phase factors. The proof sums each ladder
step by shifting an absolutely summable series with zero initial term. -/

noncomputable section
namespace Mediation.Displacement
open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 3200000

def piece (a b : ℂ) (k l h : ℕ) :=
  poly a k h * conj (poly b l h) / (h.factorial:ℂ)

theorem shift_sum {f : ℕ → ℂ} {s : ℂ} (h : HasSum f s) :
    HasSum (fun j : ℕ => (j:ℂ) * f (j-1) * ((j-1).factorial:ℂ) / (j.factorial:ℂ)) s := by
  apply (hasSum_nat_add_iff' 1).mp
  rw [sum_range_one,Nat.cast_zero,zero_mul,zero_mul,zero_div,sub_zero]
  apply h.congr_fun
  intro i
  simp only [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul]
  have hi : ((i+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast i.succ_ne_zero
  have hf : (i.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
  field_simp

theorem kernel_base (a b : ℂ) (l : ℕ) :
    HasSum (piece a b 0 l) (Complex.exp (a*conj b) * (a-b)^l) := by
  induction l with
  | zero =>
    rw [pow_zero,mul_one,Complex.exp_eq_exp_ℂ]
    unfold piece
    simpa only [poly_zero,map_pow,mul_pow] using
      (NormedSpace.expSeries_div_hasSum_exp (a*conj b))
  | succ l ih =>
    rw [pow_succ',mul_left_comm]
    have he := ((shift_sum ih).mul_left a).sub (ih.mul_left b)
    rw [← sub_mul] at he
    apply he.congr_fun
    intro h
    simp only [piece,poly_zero,raise,map_sub,map_mul,map_natCast,starRingEnd_self_apply]
    have hf : ((h-1).factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    rw [mul_assoc (h:ℂ),div_mul_cancel₀ _ hf]
    cases h with
    | zero => simp
    | succ h =>
      rw [Nat.add_sub_cancel,pow_succ' a]
      ring

theorem kernel_sum (a b : ℂ) (k l : ℕ) :
    HasSum (piece a b k l) (Complex.exp (a*conj b) * kernel k l (a-b)) := by
  induction k generalizing l with
  | zero => exact kernel_base a b l
  | succ k ih =>
    have he := (shift_sum (((ih l).mul_left (conj b)).add
      ((ih (l-1)).mul_left (l:ℂ)))).sub ((ih l).mul_left (conj a))
    rw [show Complex.exp (a * conj b) * kernel (k+1) l (a-b) =
        conj b * (Complex.exp (a*conj b) * kernel k l (a-b)) +
          (l:ℂ) * (Complex.exp (a*conj b) * kernel k (l-1) (a-b)) -
          conj a * (Complex.exp (a*conj b) * kernel k l (a-b)) by
      rw [kernel,map_sub]; ring]
    apply he.congr_fun
    intro h
    simp only [piece,raise]
    have hf : ((h-1).factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    rw [mul_assoc (h:ℂ),add_mul,mul_assoc (conj b),mul_assoc (l:ℂ),
      div_mul_cancel₀ _ hf,div_mul_cancel₀ _ hf]
    cases h with
    | zero => simp [mul_assoc]
    | succ h =>
      rw [Nat.add_sub_cancel,lower b l,map_add,map_mul,map_mul,map_natCast]
      ring

end Mediation.Displacement
