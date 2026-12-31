import Mediation.ArcSeries

/-! No floating-point approximation of the isometry is used.
The scaled rows are exactly the integers in the certificate. -/

noncomputable section
namespace Mediation.ArcPoly
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

variable {g : Mesh}

theorem binom_eq (k l : ℕ) : binom k l = (l+k).choose k := by
  rw [binom,← Nat.add_choose_mul_factorial_mul_factorial l k,mul_assoc]
  exact Nat.mul_div_cancel _ (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))

theorem q_initial (h : Valid g) (k n : ℕ) : q h k n 0 = u g ^ n := by
  induction n with
  | zero => simp [q_base]
  | succ n ih =>
    have hh := q_rec h k n 0
    simpa [pad,ih,pow_succ,mul_comm] using hh

theorem row_cast (h : Valid g) (k n l : ℕ) :
    (rowInt g k n l : ℝ) = (g.b:ℝ)^(n+l) * q h k n l := by
  have ha : (g.a:ℝ) = g.b * u g := (mul_div_cancel₀ _ (bpos h).ne').symm
  induction n generalizing l with
  | zero =>
    simp only [rowInt,binom_eq,q_base,zero_add]
    push_cast
    rw [ha,mul_pow]
    ring
  | succ n ih =>
    induction l with
    | zero =>
      rw [rowInt,rowStep,q_initial,add_zero]
      push_cast
      rw [ha,mul_pow]
    | succ l il =>
      have hr := q_rec h k n (l+1)
      simp only [pad] at hr
      rw [rowInt,rowStep]
      rw [rowInt] at il
      push_cast
      rw [ih (l+1),ih l,il,ha,show n+1+(l+1) = n+l+2 by omega,
        show n+1+l = n+l+1 by omega,show n+(l+1) = n+l+1 by omega,pow_add _ (n+l) 2,
        pow_add _ (n+l) 1]
      linear_combination -(g.b:ℝ)^(n+l)*(g.b:ℝ)^2 * hr

theorem row_scaled (h : Valid g) {m j l : ℕ} (hj : m ≤ j) (hl : m ≤ l)
    (hj' : j ≤ g.J) (hl' : l ≤ g.L) :
    ((rowInt g (2*m) (j-m) (l-m) * (g.b^(g.J-j+(g.L-l)) : ℕ) : ℤ) : ℝ) =
      (g.b:ℝ)^(g.L+g.J-2*m) * q h (2*m) (j-m) (l-m) := by
  push_cast
  rw [row_cast h,mul_right_comm,← pow_add]
  congr 2
  omega

end Mediation.ArcPoly
