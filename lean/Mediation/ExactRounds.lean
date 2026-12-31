import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorial.Basic

/-! Exact integer certificate for the eight resets followed by five free
quarter-intervals at k = 999/1000. The order of real coordinates throughout
is p, q, r, w, x, y. All integer evaluations use kernel reduction. -/

namespace Mediation.Circuit
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

abbrev IV := Fin 6 → ℤ

/-- 35964 times the generator of a single quarter-interval. -/
def drive {R : Type} [Ring R] (z : Fin 6 → R) : Fin 6 → R :=
  ![17991 * (z 2-z 0) - 7992*z 5, 9 * (z 3-z 1) + 7992*z 5,
    17991 * (z 0-z 2), 9 * (z 1-z 3), -(8991*z 5) - 9000*z 4,
    8991*z 4 + 3996*(z 0-z 1) - 9000*z 5]

/-- 29282 times the product-filter update including the lost-trace reset. -/
def refund {R : Type} [Ring R] (z : Fin 6 → R) : Fin 6 → R :=
  ![24442*z 0 + 4840*(z 1+z 2+z 3), 24442*z 1 + 4840*(z 0+z 2+z 3),
    19602*z 2, 19602*z 3, 13122*z 4 + 8080*(z 0+z 1) + 4840*(z 2+z 3), 19602*z 5]

def power (z : IV) : ℕ → IV
  | 0 => z
  | n+1 => drive (power z n)

def poly (z : IV) : ℕ → IV
  | 0 => z
  | n+1 => fun i => (n+1 : ℤ)*35964*poly z n i + power z (n+1) i

def scale (n : ℕ) := n.factorial * 35964^n

def numerator : ℕ → IV
  | 0 => ![1, 1, 0, 0, 1, 0]
  | j+1 => let z := poly (numerator j) 40
           if j < 8 then refund z else z

def denominator : ℕ → ℕ
  | 0 => 2
  | j+1 => denominator j * scale 40 * (if j < 8 then 29282 else 1)

def encloses (i : Fin 6) (n : ℕ) : Prop :=
  (n:ℤ) * denominator 13 ≤ 10^15 * numerator 13 i ∧
  10^15 * numerator 13 i ≤ (n+1 : ℤ) * denominator 13

theorem computed_box :
    encloses 0 190058921215533 ∧ encloses 1 612393214398333 ∧
    encloses 2 196557013243161 ∧ encloses 3 990851142971 := by
  unfold encloses
  decide +kernel

end Mediation.Circuit
