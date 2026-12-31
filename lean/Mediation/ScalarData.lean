import Mediation.ScalarChecked
import Mediation.OffsetCheck

/-! Integer scalar corner calculation. Arrays use the physical knot
index, with zero padding of the supplied f outside [−m,m). The chosen
positive grid weights can also be supplied directly. -/

namespace Mediation.Planes.ScalarTest
open Mediation.Cell (indices pop splineError)
set_option maxHeartbeats 2600000

def ceilQuot (a b : ℕ) := (a+b-1)/b

def tabulate (n m : ℤ) (f : ℤ → ℕ) : Array ℕ :=
  ((List.range (2*m+n).toNat).map (fun i : ℕ => f (-m+↑i))).toArray

def lookup (m : ℤ) (values : Array ℕ) (j : ℤ) := values[(j+m).toNat]?.getD 1

def updates (Q : ℕ) (n m : ℤ) (p r : ℕ) (f : ℤ → ℕ) (A : ℕ) : ℕ → Array ℕ
  | 0 => tabulate n m fun j => max 1 ((p^2*f j+r^2*f (j-n))/(p^2+r^2))
  | k+1 =>
    let previous := updates Q n m p r f A k
    let t := lookup m previous
    let μ := fun j => t j*f j/(t j+t (j+n))
    tabulate n m fun j =>
      let z := (↑(p^2*f j):ℤ)-↑(r^2*f (j-n))
      let zz := z.natAbs^2/(p^2+r^2)^2
      let ν := f (j-n)-μ (j-n)
      max 1 (Nat.sqrt (zz+A*(μ j^2+ν^2)/Q))

def choose (Q : ℕ) (n m : ℤ) (p r : ℕ) (f : ℤ → ℕ) (A steps : ℕ) :=
  lookup m (updates Q n m p r f A steps)

structure Data where
  Q : ℕ
  n : ℤ
  m : ℤ
  p : ℕ
  r : ℕ
  f : ℤ → ℕ
  t : ℤ → ℕ

namespace Data
variable (d : Data)

def sumSq := d.p^2 + d.r^2
def scale := ∑ j ∈ grid d.n d.m, d.t j
def zInt (j : ℤ) := (↑(d.p^2*d.f j):ℤ) - ↑(d.r^2*d.f (j-d.n))

def Znum (S : ℕ) := ∑ j ∈ grid d.n d.m, ceilQuot (S*(d.zInt j).natAbs^2) (d.t j)
def Wnum (S : ℕ) := ∑ j ∈ indices d.m, ceilQuot (S*d.f j^2) (d.t j+d.t (j+d.n))

def Zup : ℚ := (d.Znum d.scale:ℚ)/(d.Q^2*d.sumSq^2:ℕ)
def Wup : ℚ := (d.Wnum d.scale:ℚ)/(d.Q^2:ℕ)

def Oint (S : ℕ) (j : ℤ) : ℤ :=
  ↑(2*S*d.f j*d.f (j-d.n)*d.t j /
    (d.Q*(d.t j+d.t (j+d.n))*(d.t (j-d.n)+d.t j)))
def Dint (S : ℕ) (j : ℤ) : ℤ :=
  ((S*d.f j:ℕ):ℤ)*(d.zInt j + d.zInt (j+d.n)) /
    ↑(d.Q*d.sumSq*(d.t j+d.t (j+d.n)))

def Olist := Offset.sample (-d.m+d.n) d.m (d.Oint d.scale)
def Dlist := Offset.sample (-d.m) d.m (d.Dint d.scale)

def target (h I : ℚ) : ℚ := 1-3*(I+5*h^2/(d.n:ℚ)^4+1/10^12)
def den (h I e : ℚ) := d.target h I - 2*e*d.Wup
def limit (h I e : ℚ) := (d.target h I-d.Zup)/e-d.Wup

def verify (low h I e : ℚ) (fuel : ℕ) : Bool :=
  let b := d.den h I e
  let a := d.limit h I e
  decide (0 < b ∧ 0 < a ∧ d.Olist.length ≤ 16384 ∧ d.Dlist.length ≤ 16384) &&
    Offset.scalar d.Q d.n d.Olist d.Dlist low b a fuel

end Data

end Mediation.Planes.ScalarTest
