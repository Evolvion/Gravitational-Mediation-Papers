import Mediation.DetectorUpper

/-! Exact ladder identities for the displaced number polynomials.
The common Gaussian and number-state normalization factors are left out. -/

noncomputable section
namespace Mediation.Displacement
open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 2600000

def part (a : ℂ) (k h j : ℕ) :=
  (-conj a)^(k-j) * (h.descFactorial j:ℂ) * a^(h-j)

def poly (a : ℂ) (k h : ℕ) :=
  ∑ j ∈ range (k+1), part a k h j * (k.choose j:ℂ)

theorem pascal (k : ℕ) (f : ℕ → ℂ) :
    ∑ j ∈ range (k+2), f j * ((k+1).choose j:ℂ) =
      (∑ j ∈ range (k+1), f (j+1) * (k.choose j:ℂ)) +
      ∑ j ∈ range (k+1), f j * (k.choose j:ℂ) := by
  rw [sum_range_succ']
  simp_rw [Nat.choose_succ_succ,Nat.cast_add,mul_add]
  rw [sum_add_distrib,add_assoc]
  congr 1
  rw [sum_range_succ]
  simp only [Nat.choose_succ_self,Nat.cast_zero,mul_zero,add_zero,Nat.choose_zero_right]
  rw [sum_range_succ' (fun j => f j * (k.choose j:ℂ))]
  simp

theorem poly_zero (a : ℂ) (h : ℕ) : poly a 0 h = a^h := by
  simp [poly,part]

theorem raise (a : ℂ) (k h : ℕ) :
    poly a (k+1) h = (h:ℂ) * poly a k (h-1) - conj a * poly a k h := by
  rw [poly,pascal,poly,poly,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  have he : k+1-j = k-j+1 := by have := mem_range.mp hj; omega
  unfold part
  rw [he,Nat.add_sub_add_right,pow_succ _ (k-j)]
  cases h with
  | zero =>
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.succ_pos j)]
    push_cast
    ring
  | succ h =>
    rw [Nat.succ_descFactorial_succ,Nat.add_sub_add_right,Nat.add_sub_cancel]
    push_cast
    ring

theorem lower (a : ℂ) (k h : ℕ) :
    poly a k (h+1) = a * poly a k h + (k:ℂ) * poly a (k-1) h := by
  induction k generalizing h with
  | zero => simp [poly_zero,pow_succ']
  | succ k ih =>
    rw [raise,raise,ih,Nat.add_sub_cancel,Nat.add_sub_cancel]
    have he : (h:ℂ)*poly a k h =
        (h:ℂ)*(a*poly a k (h-1)+(k:ℂ)*poly a (k-1) (h-1)) := by
      cases h with
      | zero => simp
      | succ h => rw [ih,Nat.add_sub_cancel]
    have hh : (k:ℂ)*poly a k h =
        (k:ℂ)*((h:ℂ)*poly a (k-1) (h-1)-conj a*poly a (k-1) h) := by
      cases k with
      | zero => simp
      | succ k => rw [raise,Nat.add_sub_cancel]
    push_cast
    linear_combination he - hh

/-- Polynomial factor of the number-state overlap kernel. -/
def kernel : ℕ → ℕ → ℂ → ℂ
  | 0,l,z => z^l
  | k+1,l,z => (l:ℂ)*kernel k (l-1) z - conj z * kernel k l z

theorem kernel_origin (k l : ℕ) : kernel k l 0 = if k = l then (k.factorial:ℂ) else 0 := by
  induction k generalizing l with
  | zero =>
    cases l with
    | zero => simp [kernel]
    | succ l => simp [kernel]
  | succ k ih =>
    cases l with
    | zero => simp [kernel]
    | succ l =>
      simp only [kernel,ih,map_zero,zero_mul,sub_zero,Nat.add_sub_cancel,Nat.add_right_cancel_iff]
      by_cases h : k = l
      · subst l
        simp [Nat.factorial_succ]
      simp [h]

end Mediation.Displacement
