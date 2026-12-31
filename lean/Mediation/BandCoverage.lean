import Mediation.BandChoice

/-! No mass is counted twice in the three-column decomposition.
An empty pair may discard mass, which remains in the charged tail. -/

noncomputable section
namespace Mediation.Band
open Mediation.Cell Mediation.Planes
open Real

variable {n : ℤ}

theorem split_le (x y : ℕ) : splitOff x y ≤ x := min_le_left _ _

theorem mass_cover (hn : 0 < n) (F : ℤ → ℕ) (j : ℤ) :
    (masses n F j).2+(masses n F (j+n)).1 ≤ F j := by
  by_cases h₁ : j < -2*n
  · simp [masses,show ¬(-n ≤ j) by omega,show ¬(-n ≤ j+n) by omega,show ¬(0 ≤ j) by omega,
      show ¬(0 ≤ j+n) by omega,show ¬(n ≤ j) by omega,show ¬(n ≤ j+n) by omega]
  by_cases h₂ : j < -n
  · simp [masses,show ¬(-n ≤ j) by omega,show -n ≤ j+n by omega,
      show j+n < 0 by omega,show ¬(0 ≤ j) by omega,show ¬(n ≤ j) by omega]
  by_cases h₃ : j < 0
  · have := split_le (F j) (F (j-n))
    simp [masses,not_lt.mp h₂,h₃,show 0 ≤ j+n by omega,show j+n < n by omega,
      show j+n-2*n = j-n by omega,show ¬(j+n < 0) by omega]
    omega
  by_cases h₄ : j < n
  · have := split_le (F j) (F (j+n))
    simp [masses,h₃,not_lt.mp h₃,h₄,show ¬(j+n < 0) by omega,
      show ¬(j+n < n) by omega,show n ≤ j+n by omega,show j+n < 2*n by omega]
    omega
  have ha : masses n F (j+n) = (0,0) := by
    simp [masses,show ¬(j+n < 0) by omega,show ¬(j+n < n) by omega,show ¬(j+n < 2*n) by omega]
  rw [ha]
  simp [masses,h₃,h₄]
  split <;> simp

theorem metric_le (a b E cap x y : ℕ) :
    (metric a b E cap x y).l ≤ x ∧ (metric a b E cap x y).r ≤ y := by
  unfold metric
  split <;> simp [TripleNat.empty]

theorem blocks_cover (hn : 0 < n) (F : ℤ → ℕ) (a b E cap : ℕ) (j : ℤ) :
    (blocks n F a b E cap j).r+(blocks n F a b E cap (j+n)).l ≤ F j := by
  exact le_trans (Nat.add_le_add (metric_le _ _ _ _ _ _).2 (metric_le _ _ _ _ _ _).1)
    (mass_cover hn F j)

theorem blocks_off (hn : 0 < n) (F : ℤ → ℕ) (a b E cap : ℕ) (j : ℤ)
    (hj : j ∉ centers n) : blocks n F a b E cap j = TripleNat.empty Q := by
  rw [centers,Finset.mem_Ico] at hj
  have hm : masses n F j = (0,0) := by
    unfold masses
    split_ifs <;> first | rfl | omega
  simp [blocks,hm,metric]

end Mediation.Band
