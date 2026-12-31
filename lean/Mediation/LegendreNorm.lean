import Mediation.LegendreRows

/-! The sum of squares of the real zonal coefficients is one.
Successive derivatives cancel by the Legendre differential equation.
This proof includes the endpoints and never divides by 1 - x². -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

def ratio (n m : ℕ) := fac (n-m) / fac (n+m)

theorem ratio_pos (n m : ℕ) : 0 < ratio n m := div_pos (fac_pos _) (fac_pos _)

theorem ratio_zero (n : ℕ) : ratio n 0 = 1 := by simp [ratio,(fac_pos n).ne']

theorem ratio_step {n m : ℕ} (hm : m < n) :
    ratio n m = ratio n (m+1) * ((n:ℝ)+m+1) * ((n:ℝ)-m) := by
  rw [ratio,ratio,show n-m = n-(m+1)+1 by omega,fac_succ,← Nat.add_assoc n m 1,fac_succ]
  push_cast [Nat.cast_sub (show m+1 ≤ n by omega)]
  have hn := fac_pos (n+m)
  field_simp
  ring

def share (n m : ℕ) (x : ℝ) :=
  ratio n m * (1-x^2)^m * leg n m x^2

def flux (n m : ℕ) (x : ℝ) :=
  2 * ratio n m * (1-x^2)^m * leg n m x * leg n (m+1) x

theorem share_derivative {n m : ℕ} (hm : m < n) (x : ℝ) :
    HasDerivAt (fun y => 2 * share n (m+1) y) (flux n (m+1) x - flux n m x) x := by
  have hh := ((((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).pow 2)).pow (m+1)).mul
    ((leg_derivative n (m+1) x).pow 2)).const_mul (2 * ratio n (m+1))
  convert hh using 1
  · funext y
    simp only [share, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
    ring
  · simp only [flux,Pi.pow_apply,Pi.sub_apply,Nat.cast_succ,Nat.add_sub_cancel,
      Nat.reduceSub,pow_one,ratio_step hm,pow_succ (1-x^2) m]
    linear_combination - (2 * ratio n (m+1) * (1-x^2)^m * leg n (m+1) x) *
      legendre_equation n m x

def cumulative (n k : ℕ) (x : ℝ) :=
  leg n 0 x ^ 2 + ∑ m ∈ Finset.range k, 2 * share n (m+1) x

theorem telescoping {n k : ℕ} (hk : k ≤ n) (x : ℝ) :
    HasDerivAt (cumulative n k) (flux n k x) x := by
  induction k with
  | zero =>
    convert (leg_derivative n 0 x).pow 2 using 1
    · funext y
      simp [cumulative]
    · simp [flux,ratio_zero]
  | succ k ih =>
    convert (ih (by omega)).add (share_derivative hk x) using 1
    · funext y
      simp only [cumulative,Finset.sum_range_succ,Pi.add_apply,add_assoc]
    · ring

theorem addition_norm (n : ℕ) (x : ℝ) :
    leg n 0 x ^ 2 + ∑ m ∈ Finset.range n, 2 * share n (m+1) x = 1 := by
  have h (y : ℝ) : HasDerivAt (cumulative n n) 0 y := by
    have hh := telescoping (le_refl n) y
    rw [flux,leg_tail n (n+1) y (by omega),mul_zero] at hh
    exact hh
  have he := is_const_of_deriv_eq_zero (fun y => (h y).differentiableAt)
    (fun y => (h y).deriv) x 1
  change cumulative n n x = _
  rw [he]
  simp [cumulative,leg_pole,share]

end Mediation.Harmonic
