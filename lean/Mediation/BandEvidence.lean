import Mediation.BandTree

/-! A checked sample can serve adjacent rectangles with the same
population and line. The frequency test starts no higher, the
squared boost is no smaller, and the interpolation cost is no lower. -/

namespace Mediation.Band
open Mediation.Planes

structure Evidence where
  c : Corner
  cap : ℕ
  k : ℕ
  valid : (c.line.check && c.verify cap k) = true

def compatible (b : Box) (p : Line) (q : ℚ) (x : Evidence) : Bool :=
  decide (x.c.line.h = p.h ∧ x.c.line.n = p.n ∧ x.c.line.m = p.m ∧ x.c.q = q ∧
    b.bonus ≤ x.c.boost ∧ x.c.ω ≤ 2*b.z ∧ b.loss ≤ x.c.I)

def link (b : Box) (a d f g : Evidence) : Bool :=
  decide (0 < b.z ∧ b.z < b.y ∧ 0 < b.l ∧ b.l < b.r) &&
    compatible b {a.c.line with h := b.z} b.l a &&
    compatible b {a.c.line with h := b.z} b.r d &&
    compatible b {f.c.line with h := b.y} b.l f &&
    compatible b {f.c.line with h := b.y} b.r g

end Mediation.Band
