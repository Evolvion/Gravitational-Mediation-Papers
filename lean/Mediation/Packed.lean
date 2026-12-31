import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Int.Basic

/-! Integer evaluation for the all-axis certificates. A pair stores a
polynomial at a large integer and a bound on the sum of absolute
coefficients. The soundness proof handles negative intermediate values. -/

namespace Mediation.ArcPoly

def radix : ℤ := 2^4096

structure Pack where
  code : ℤ
  mass : ℤ

def C (n : ℤ) : Pack := ⟨n, n.natAbs⟩
def Y : Pack := ⟨radix,1⟩

instance : Add Pack := ⟨fun p q => ⟨p.code + q.code, p.mass + q.mass⟩⟩
instance : Mul Pack := ⟨fun p q => ⟨p.code * q.code, p.mass * q.mass⟩⟩
instance : Neg Pack := ⟨fun p => ⟨-p.code, p.mass⟩⟩
instance : Sub Pack := ⟨fun p q => p + -q⟩

def raised (p : Pack) : ℕ → Pack
  | 0 => C 1
  | n+1 => raised p n * p

def total (f : ℕ → Pack) : ℕ → Pack
  | 0 => C 0
  | n+1 => total f n + f n

def smallDigits : ℕ → ℤ → Bool
  | 0,k => k == 0
  | n+1,k => decide (2*(k%radix) < radix) && smallDigits n (k/radix)

def good (p : Pack) (n : ℕ) : Bool :=
  decide (2*p.mass < radix) && decide (0 < p.code%radix) && smallDigits n p.code

/-- Biased decimal coefficients, constant term on the right. -/
def read (r : ℕ) : ℕ → Pack
  | 0 => C 0
  | k+1 => C ((r % 10^16 : ℕ) - (5*10^15 : ℤ)) + Y * read (r / 10^16) k

end Mediation.ArcPoly
