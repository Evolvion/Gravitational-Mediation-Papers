import Mediation.TriplePrimitive
import Mediation.OffsetCheck

/-! Exact integer accumulation and rational decision procedure for the
matrix corners. Empty triples pad the potential center interval. The
positive overlap and coverage obligations on the inputs are separate
from the arithmetic test. -/

namespace Mediation.Planes.TripleNat

structure Batch where
  Q : ℕ
  a : ℕ
  b : ℕ
  E : ℕ
  H : ℕ
  n : ℤ
  m : ℤ
  F : ℤ → ℕ
  U : ℤ → TripleNat
  ω : ℚ
  h : ℚ
  I : ℚ
  η : ℚ
  fuel : ℕ

namespace Batch
variable (p : Batch)

def count (lo hi : ℤ) := (hi-lo).toNat
def accumulate (lo : ℤ) (f : ℤ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => accumulate lo f i + f (lo+i)

def total (lo hi : ℤ) (f : ℤ → ℕ) := accumulate lo f (count lo hi)
def all (lo : ℤ) (f : ℤ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => all lo f i && f (lo+i)

def scale := (p.a+p.b)*p.Q
def output (j : ℤ) := (p.U j).pack p.Q p.a p.b p.E p.H

structure Totals where
  out : TripleOut
  mass : ℕ
  ok : Bool

def addOut (x y : TripleOut) : TripleOut :=
  ⟨x.base.add y.base,x.Z.add y.Z,x.Y.add y.Y,x.D.add y.D,
    x.C₁.add y.C₁,x.C₂.add y.C₂,x.O.add y.O⟩

def fold : ℕ → Totals
 | 0 => ⟨⟨0,0,0,0,0,0,0⟩,0,true⟩
 | i+1 =>
   let r := fold i
   let u := p.U (-p.n+i)
   let o := p.output (-p.n+i)
   ⟨addOut r.out o,r.mass.add (u.l.add u.r),r.ok && u.validPack p.Q p.a p.b⟩

def totals := fold p (count (-p.n) (2*p.n))

def OK := p.totals.ok
def spec := Offset.sample (-p.n) (2*p.n) (fun j => ((p.output j).O:ℤ))
def summed (f : TripleOut → ℕ) := f p.totals.out
def number (f : TripleOut → ℕ) := (p.summed f:ℚ)/p.scale
def tail : ℚ :=
  ((total (-p.m) p.m p.F:ℚ) -
    p.totals.mass)/p.Q
def envelope := ((p.summed TripleOut.O:ℚ)+count (-p.n) (2*p.n))/p.Q
def error := 5*p.h^2/(p.n:ℚ)^4+1/10^12+p.I
def A := 2-3*p.error-3*p.tail-p.number TripleOut.base
def B := p.number TripleOut.Z-p.number TripleOut.Y/(1-p.η)-p.envelope
def τ := p.η-(p.number TripleOut.D)^2/(p.number TripleOut.C₁*p.B)
def limit := 4*p.A*p.number TripleOut.C₂*p.τ
def verify : Bool :=
  p.OK && decide (0 < p.η ∧ p.η < 1 ∧ 0 < p.number TripleOut.C₁ ∧
    0 < p.number TripleOut.C₂ ∧ 0 < p.A ∧ 0 < p.B ∧ 0 < p.τ) &&
    Offset.matrix p.Q p.n p.spec (2*p.ω) p.limit p.fuel

end Batch
end Mediation.Planes.TripleNat
