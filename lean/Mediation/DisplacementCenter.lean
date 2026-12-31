import Mediation.DisplacementKernel

/-! Gaussian factors, the phase from recentering, and normalization of
each column of the displaced number basis. -/

noncomputable section
namespace Mediation.Displacement
open Mediation.Krylov
open scoped ComplexConjugate
set_option maxHeartbeats 2600000

def gaussian (a b : ℂ) :=
  Complex.exp (a*conj b - (a*conj a + b*conj b)/2)

def overlap (a b : ℂ) (k l : ℕ) := gaussian a b * kernel k l (a-b)

def centered (a c : ℂ) (k h : ℕ) := gaussian a c * poly (a-c) k h

theorem shift_cancel (a b c : ℂ) :
    gaussian a c * conj (gaussian b c) * Complex.exp ((a-c)*conj (b-c)) = gaussian a b := by
  unfold gaussian
  rw [← Complex.exp_conj,← Complex.exp_add,← Complex.exp_add]
  congr 1
  simp only [map_sub,map_add,map_mul,map_div₀,map_ofNat,starRingEnd_self_apply]
  ring

theorem gaussian_self (a : ℂ) : gaussian a a = 1 := by
  rw [gaussian,add_self_div_two,sub_self,Complex.exp_zero]

theorem gaussian_bound (a c : ℂ) : ‖gaussian a c‖ ≤ 1 := by
  have hh := shift_cancel a a c
  rw [gaussian_self,Complex.mul_conj,Complex.mul_conj] at hh
  have h : Complex.normSq (gaussian a c) * Real.exp (Complex.normSq (a-c)) = 1 := by
    exact_mod_cast (show ((Complex.normSq (gaussian a c) *
      Real.exp (Complex.normSq (a-c)) : ℝ):ℂ) = 1 by
      rw [Complex.ofReal_mul,Complex.ofReal_exp]; exact hh)
  have he : 1 ≤ Real.exp (Complex.normSq (a-c)) :=
    Real.one_le_exp_iff.mpr (Complex.normSq_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow,← Complex.normSq_eq_norm_sq]
  exact (le_mul_of_one_le_right (Complex.normSq_nonneg _) he).trans_eq h

theorem overlap_sum (a b c : ℂ) (k l : ℕ) :
    HasSum (fun h => centered a c k h * conj (centered b c l h) / (h.factorial:ℂ))
      (overlap a b k l) := by
  have hh := (kernel_sum (a-c) (b-c) k l).mul_left (gaussian a c * conj (gaussian b c))
  rw [← mul_assoc,shift_cancel,sub_sub_sub_cancel_right] at hh
  apply hh.congr_fun
  intro h
  rw [piece,centered,centered,map_mul]
  ring

theorem overlap_self (a : ℂ) (k l : ℕ) :
    overlap a a k l = if k = l then (k.factorial:ℂ) else 0 := by
  rw [overlap,sub_self,kernel_origin,gaussian_self,one_mul]

variable {n : ℕ}

def weights (a : Points n) (w : Register n) (c : ℂ) : Register n :=
  WithLp.toLp 2 fun i => gaussian (a i) c * w i

theorem weights_bound (a : Points n) (w : Register n) (c : ℂ) :
    ‖weights a w c‖ ≤ ‖w‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i _
  change ‖gaussian (a i) c * w i‖ ^ 2 ≤ ‖w i‖ ^ 2
  rw [norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (gaussian_bound _ _)) _

theorem weights_mask (a : Points n) (w : Register n) (c : ℂ) (s : Finset (Idx n)) :
    weights a (mask s w) c = mask s (weights a w c) := by
  ext i
  simp [weights,mask_apply]

end Mediation.Displacement
