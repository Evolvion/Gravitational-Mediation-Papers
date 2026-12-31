import Mediation.FockBell

/-! Squeezed-vacuum input. The infinite series is grouped by total
degree in q, the ratio of successive Schmidt amplitudes. A uniform
summable bound controls every choice of the two channels. -/

noncomputable section
namespace Mediation.Fock
open Finset
set_option maxHeartbeats 1500000
variable (A B : Channel)

def shell (n : ℕ) := ∑ i ∈ range (n+1), term A B i (n-i)

def weighted (q : ℝ) (n : ℕ) := q^n * shell A B n

/-- Bell fidelity minus one half on the normalized squeezed input. -/
def score (q : ℝ) := (1-q^2) * ∑' n, weighted A B q n

theorem weighted_bound {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    ‖weighted A B q n‖ ≤ (2*q)^n := by
  have hh : |shell A B n| ≤ 2^n := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (s:=range (n+1)) (fun i _ => term_abs A B i (n-i))).trans
    rw [sum_const,card_range,nsmul_eq_mul,mul_one]
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=n))
  rw [weighted,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hq _),mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right hh (pow_nonneg hq _)

theorem weighted_summable {q : ℝ} (hq : 0 ≤ q) (hu : q < 1/2) :
    Summable (weighted A B q) :=
  .of_norm_bounded (summable_geometric_of_lt_one (by positivity) (by linarith : 2*q < 1))
    (weighted_bound A B hq)

theorem tail {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1/4) (m : ℕ) :
    (∑' n, weighted A B q (n+m)) ≤ 2*(2*q)^m := by
  have hn : 0 ≤ 2*q := by positivity
  have hl : 2*q < 1 := by linarith
  have hp := (summable_geometric_of_lt_one hn hl).mul_right ((2*q)^m)
  have he (n : ℕ) : ‖weighted A B q (n+m)‖ ≤ (2*q)^n * (2*q)^m := by
    rw [← pow_add]
    exact weighted_bound A B hq _
  have hs := Summable.of_norm_bounded hp he
  apply (hs.tsum_le_tsum (fun n => (le_abs_self _).trans (he n)) hp).trans
  rw [tsum_mul_right,tsum_geometric_of_lt_one hn hl]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hn _)
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-2*q)]
  linarith

theorem first_three (q : ℝ) :
    ∑ n ∈ range 3, weighted A B q n =
      term A B 0 0 + q * (2*term A B 1 0) +
        q^2 * (2*term A B 2 0 + term A B 1 1) := by
  norm_num [weighted,shell,sum_range_succ,term_symm A B 1 0,term_symm A B 2 0]
  ring

def overlap (n : ℕ) := Real.sqrt ((response A n + vacuum A)*(response B n + vacuum B))

/-- The manuscript's pure-state inequality with an explicit cubic error. -/
theorem pure_bound (ha : VacuumBasis A) {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1/4) :
    score A B q ≤ (1-q^2) * (-(vacuum A+vacuum B)/2 + vacuum A*vacuum B +
      q*overlap A B 1 + q^2*overlap A B 2 + 16*q^3) := by
  rw [score,← (weighted_summable A B hq (by linarith)).sum_add_tsum_nat_add 3,
    first_three,vacuum_term _ _ ha]
  apply mul_le_mul_of_nonneg_left _ (by nlinarith : 0 ≤ 1-q^2)
  have h1 : 2 * term A B 1 0 ≤ overlap A B 1 := term_geometric A B (by decide)
  have h2 : 2 * term A B 2 0 ≤ overlap A B 2 := term_geometric A B (by decide)
  have h3 := add_le_of_nonpos_right (a:=2*term A B 2 0) (term_diag A B 1)
  linarith only [mul_le_mul_of_nonneg_left h1 hq,
    mul_le_mul_of_nonneg_left (h3.trans h2) (sq_nonneg q),tail A B hq hu 3]

theorem vacuum_small (ha : VacuumBasis A) {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1/4)
    (hs : 0 ≤ score A B q) : vacuum A + vacuum B ≤ 24*q := by
  have hp : 0 < 1-q^2 := by nlinarith
  rw [score,← (weighted_summable A B hq (by linarith)).sum_add_tsum_nat_add 1] at hs
  have hz := nonneg_of_mul_nonneg_right hs hp
  have he : weighted A B q 0 = term A B 0 0 := by simp [weighted,shell]
  rw [sum_range_one,he] at hz
  linarith only [hz,tail A B hq hu 1,vacuum_cost A B ha]

theorem overlap_mean (n : ℕ) :
    overlap A B n ≤ (response A n + response B n + vacuum A + vacuum B)/2 := by
  have h1 := response_nonneg A n
  have h2 := response_nonneg B n
  have h3 : 0 ≤ vacuum A := response_nonneg A 0
  have h4 : 0 ≤ vacuum B := response_nonneg B 0
  rw [overlap,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  linarith only [sq_nonneg (response A n + vacuum A - (response B n + vacuum B))]

end Mediation.Fock
