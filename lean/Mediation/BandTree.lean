import Mediation.BandChoice

/-! A rectangle can be bisected at any rational coordinate. No
heuristic, suggested split, or tolerance enters the acceptance rule.
The same endpoints are passed to both children by construction. -/

namespace Mediation.Band
open Mediation.Planes

structure Box where
  z : ℚ
  y : ℚ
  l : ℚ
  r : ℚ

structure Edge where
  m : ℕ
  left : ℕ
  right : ℕ

structure Recipe where
  n : ℕ
  cap : ℕ
  low : Edge
  high : Edge

namespace Box
variable (b : Box)

def bonus := (b.l+b.r)^2/(4*b.l*b.r)
def loss := 3/8*((b.y-b.z)/b.z)^2
def corner (p : Line) (q : ℚ) : Corner := ⟨p,q,b.bonus,2*b.z,b.loss⟩
def test (p : Line) (cap : ℕ) (e : Edge) : Bool :=
  p.check && (b.corner p b.l).verify cap e.left && (b.corner p b.r).verify cap e.right
def verify (w : Recipe) : Bool :=
  decide (0 < b.z ∧ b.z < b.y ∧ 0 < b.l ∧ b.l < b.r) &&
    b.test ⟨b.z,w.n,w.low.m⟩ w.cap w.low && b.test ⟨b.y,w.n,w.high.m⟩ w.cap w.high

end Box

inductive Tree where
  | leaf (w : Recipe)
  | splitH (h : ℚ) (a b : Tree)
  | splitQ (q : ℚ) (a b : Tree)

def Tree.verify : Tree → Box → Bool
  | .leaf w, b => b.verify w
  | .splitH h a c, b => a.verify {b with y := h} && c.verify {b with z := h}
  | .splitQ q a c, b => a.verify {b with r := q} && c.verify {b with l := q}

def domain : Box := ⟨5/3,25,1,10⟩

end Mediation.Band
