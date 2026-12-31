import Mathlib.Data.Nat.Basic

/-! Integer arithmetic for one three-column certificate. All sites
use common positive population numerators a,b with p=a+b. The edge
integers have unit 1/Q. The center and outer metric entries have unit
1/(pQ), while the overall multiplier has unit 1/Q. The zero block is
represented by l=r=c=d=0 and α=Q. -/

namespace Mediation.Planes

structure TripleNat where
  l : ℕ
  r : ℕ
  c : ℕ
  d : ℕ
  α : ℕ

structure TripleOut where
  base : ℕ
  Z : ℕ
  Y : ℕ
  D : ℕ
  C₁ : ℕ
  C₂ : ℕ
  O : ℕ

namespace TripleNat
variable (u : TripleNat) (Q a b E H : ℕ)

def ceil (n d : ℕ) := (n+(d-1))/d
def diff (x y : ℕ) := x-y+(y-x)
def x := (a+b)*u.l
def y := (a+b)*u.r
def s := a*u.l
def t := b*u.r
def z := diff (a*u.r) (b*u.l)
def T := u.s a+u.t b+u.c
def Tz := u.s a+u.t b+(u.z a b)^2/u.c
def det := u.s a*u.t b-u.d^2
def delta := u.det a b+u.c*u.T a b
def h₁ := (u.t b+u.c)*u.x a b-u.d*u.y a b
def h₂ := (u.s a+u.c)*u.y a b-u.d*u.x a b
def v₁ := (u.t b+u.c)*u.x a b+u.d*u.y a b
def v₂ := (u.s a+u.c)*u.y a b+u.d*u.x a b
def W := u.h₁ a b*u.x a b+u.h₂ a b*u.y a b
def center := if b*u.l ≤ a*u.r then u.s a else u.t b
def d₁ := diff (u.x a b*u.delta a b) ((u.c+b*u.l-a*u.r)*u.v₁ a b)
def d₂ := diff (u.y a b*u.delta a b) ((u.c+a*u.r-b*u.l)*u.v₂ a b)

def empty (Q : ℕ) : TripleNat := ⟨0,0,0,0,Q⟩

def valid : Bool :=
  if u.l = 0 then decide (u.r=0 ∧ u.c=0 ∧ u.d=0 ∧ u.α=Q)
  else decide (0 < u.r ∧ u.z a b ≤ u.c ∧ Q ≤ u.α ∧ 0 < u.det a b ∧
    u.d*u.y a b ≤ (u.t b+u.c)*u.x a b ∧ u.d*u.x a b ≤ (u.s a+u.c)*u.y a b)

/-- The first six bounds are in units 1/((a+b)Q), the spectrum
entry O in units 1/Q. E/Q is the squared coherence cap, H/Q is an
upper bound on its square root. -/
def out : TripleOut where
  base := ceil ((u.α^2*u.T a b+Q^2*(u.Tz a b+1))*u.delta a b+Q*E*u.W a b)
    (Q*u.α*u.delta a b)
  Z := Q*(u.Tz a b-2*u.d)/u.α
  Y := ceil (E*((u.v₁ a b*u.x a b+u.v₂ a b*u.y a b)*u.delta a b+
      2*u.c*u.v₁ a b*u.v₂ a b)) (u.α*(u.delta a b)^2)
  D := ceil (H*(u.d₁ a b+u.d₂ a b)) (u.α*u.delta a b)
  C₁ := Q*(u.c+u.z a b)^2*u.det a b/(u.c*u.α*(u.det a b+u.c*u.center a b))
  C₂ := 4*Q*u.det a b/(u.α*(u.s a+u.t b+2*u.d))
  O := 2*((u.α^2-Q^2)*u.d*(u.delta a b)^2+E*Q*u.c*u.h₁ a b*u.h₂ a b)/
    ((a+b)*Q*u.α*(u.delta a b)^2)

end TripleNat
end Mediation.Planes
