import Mediation.AngularFactor
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Legendre polynomials and the whole table of ordinary derivatives.
The coupled recurrence is polynomial at both poles. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

def leg (n m : ℕ) (x : ℝ) : ℝ :=
  match n, m with
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | l+1, 0 => x * leg l 0 x - (1-x^2) * leg l 1 x / ((l:ℝ)+1)
  | l+1, k+1 => x * leg l (k+1) x + ((l:ℝ)+k+1) * leg l k x

theorem leg_tail (n m : ℕ) (x : ℝ) (h : n < m) : leg n m x = 0 := by
  induction n generalizing m with
  | zero => cases m with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases m with
    | zero => omega
    | succ k => rw [leg,ih (k+1) (by omega),ih k (by omega)]; ring

theorem leg_pole (n : ℕ) : leg n 0 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [leg,ih]; ring

theorem legendre_recurrence (n : ℕ) (x : ℝ) :
    ((n:ℝ)+2) * leg (n+2) 0 x =
      (2*n+3 : ℝ) * x * leg (n+1) 0 x - (n+1 : ℝ) * leg n 0 x := by
  simp only [leg]
  push_cast
  have he : (n:ℝ)+1+1 = (n:ℝ)+2 := by ring
  rw [he]
  field_simp
  ring

theorem legendre_equation (n m : ℕ) (x : ℝ) :
    (1-x^2) * leg n (m+2) x = 2*((m:ℝ)+1)*x*leg n (m+1) x -
      ((n:ℝ)+m+1)*((n:ℝ)-m)*leg n m x := by
  induction n generalizing m with
  | zero =>
    cases m <;> simp [leg]
  | succ n ih =>
    cases m with
    | zero =>
      simp only [leg]
      push_cast
      have h := ih 0
      push_cast at h
      field_simp
      linear_combination x * ((n:ℝ)+1) * h
    | succ m =>
      simp only [leg]
      have h0 := ih m
      have h1 := ih (m+1)
      push_cast at h1 ⊢
      linear_combination x*h1 + ((n:ℝ)+m+3)*h0

theorem leg_derivative (n m : ℕ) (x : ℝ) : HasDerivAt (leg n m) (leg n (m+1) x) x := by
  induction n generalizing m with
  | zero =>
    cases m <;> simp only [leg] <;> exact hasDerivAt_const _ _
  | succ n ih =>
    cases m with
    | zero =>
      have he := ((hasDerivAt_id' x).mul (ih 0)).sub
        ((((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).pow 2)).mul (ih 1)).div_const
          ((n:ℝ)+1))
      convert he using 1
      · funext y
        rw [leg]
        rfl
      · simp [leg]
        have h := legendre_equation n 0 x
        push_cast at h ⊢
        field_simp
        linear_combination h
    | succ m =>
      have he := ((hasDerivAt_id' x).mul (ih (m+1))).add
        ((ih m).const_mul ((n:ℝ)+m+1))
      convert he using 1
      · funext y
        rw [leg]
        rfl
      · rw [leg]
        push_cast
        ring

end Mediation.Harmonic
