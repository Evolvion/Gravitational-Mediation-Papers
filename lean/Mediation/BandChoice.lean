import Mediation.BandNodes
import Mediation.TripleRoot
import Mediation.TripleBatch
import Mediation.BandMetric

/-! Generating the integer metrics. The choices have no presumed
optimality. The independent Boolean tests check their admissibility
and the actual margin, even when the generating rules are changed. -/

namespace Mediation.Band
open Mediation.Planes

def splitOff (x y : ℕ) := min x ((fastRoot (x*y)+49)/50)

def metric (a b E cap l r : ℕ) : TripleNat :=
  if l = 0 ∨ r = 0 then TripleNat.empty Q
  else
    let x := (a+b)*l
    let y := (a+b)*r
    let s := a*l
    let t := b*r
    let z := TripleNat.diff (a*r) (b*l)
    let c := z + z*E*min l r/(2*Q*max l r)
    let d := min (min ((t+c)*x/y) ((s+c)*y/x)) (fastRoot (cap^2*s*t)/10000)
    let u : TripleNat := ⟨l,r,c,d,Q⟩
    let α := max Q (fastRoot ((Q^2*u.Tz a b*u.delta a b+Q*E*u.W a b)/(u.T a b*u.delta a b)))
    ⟨l,r,c,d,α⟩

def masses (n : ℤ) (F : ℤ → ℕ) (j : ℤ) : ℕ × ℕ :=
  if -n ≤ j ∧ j < 0 then (F (j-n),splitOff (F j) (F (j-n)))
  else if 0 ≤ j ∧ j < n then
    (F (j-n)-splitOff (F (j-n)) (F (j-2*n)), F j-splitOff (F j) (F (j+n)))
  else if n ≤ j ∧ j < 2*n then (splitOff (F (j-n)) (F j), F j)
  else (0,0)

def blocks (n : ℤ) (F : ℤ → ℕ) (a b E cap : ℕ) (j : ℤ) : TripleNat :=
  let m := masses n F j
  metric a b E cap m.1 m.2

structure Corner where
  line : Line
  q : ℚ
  boost : ℚ
  ω : ℚ
  I : ℚ

namespace Corner
variable (c : Corner)

def p := c.q.num.toNat
def r := c.q.den
def a := c.p^2
def b := c.r^2
def norm : ℚ := 4*c.a*c.b/((c.a+c.b:ℕ):ℚ)^2
def vis := c.boost*c.line.attenuation
def E := ⌈c.norm*c.vis*Q⌉₊
def H := fastRoot (c.E*Q)+1
def check : Bool := decide (3*c.line.n ≤ 16384 ∧ 0 < c.q ∧ 0 < c.ω ∧ c.vis ≤ 1 ∧ 0 < c.E ∧ (c.E:ℚ)/Q ≤ c.norm)

def batch (cap k : ℕ) : TripleNat.Batch :=
  let v := c.line.nodes
  let f := v.sample c.line.m
  ⟨Q,c.a,c.b,c.E,c.H,c.line.n,c.line.m,f,blocks c.line.n f c.a c.b c.E cap,
   c.ω,c.line.h,c.I,(k:ℚ)/20,256⟩

def start := ⌊c.norm*c.line.attenuation*Q⌋₊
def scalar (steps : ℕ) : ScalarTest.Data :=
  let v := c.line.nodes
  let f := v.sample c.line.m
  let pr : Proposal := ⟨c.line.n,f,c.a,c.b,c.start⟩
  ⟨Q,c.line.n,c.line.m,c.p,c.r,f,pr.table steps⟩

def verify (cap k : ℕ) : Bool :=
  c.check && if cap = 0 then (c.scalar k).verify c.ω c.line.h c.I (c.E/Q:ℚ) 256
    else (c.batch cap k).verify

end Corner

end Mediation.Band
