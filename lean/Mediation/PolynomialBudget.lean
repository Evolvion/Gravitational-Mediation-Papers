import Mediation.Packed

/-! A rational resolvent majorant, together with polynomial families
of forbidden vectors. All rounded weights are upward bounds. -/
namespace Mediation.ArcPoly

structure Mesh where
  p : ℕ
  mixed : Bool
  a : ℕ
  b : ℕ
  L : ℕ
  J : ℕ
  left : ℕ
  right : ℕ
  K : ℕ
  data : ℕ → ℕ

def unit : ℤ := 10^9
def levelN : ℤ := 707106780

def sign (minus : Bool) : ℤ := if minus then -1 else 1

def rounded (g : Mesh) (minus : Bool) (j : ℕ) : ℤ :=
  let v : ℤ := (g.b^(2*j+1) : ℕ)
  let d := levelN*v - sign minus * unit * (g.a^(2*j+1) : ℕ)
  unit^2*v / d + 1

def tail (g : Mesh) (minus : Bool) : ℤ :=
  if minus then unit^2 / levelN + 1 else rounded g false (g.J+1)

def t : Pack := C 5 + C 5 * Y
def r (g : Mesh) : Pack := C g.left + C g.right * Y
def sineSq (g : Mesh) := t*t - r g * r g

def polyLeg (g : Mesh) : ℕ → ℕ → Pack
  | 0,0 => C 1
  | 0,_+1 => C 0
  | n+1,0 => C (n+1 : ℕ) * r g * polyLeg g n 0 - sineSq g * polyLeg g n 1
  | n+1,m+1 => C (n+1 : ℕ) * (r g * polyLeg g n (m+1) + C (n+m+1 : ℕ) * polyLeg g n m)

def idx (g : Mesh) (minus : Bool) (l m : ℕ) : ℕ :=
  if l < g.p then g.L+1-g.p + (if minus then 2*g.p-1 else 0) + l + m else l-g.p

def coef (g : Mesh) (minus : Bool) (l m : ℕ) := read (g.data (idx g minus l m)) g.K

def square (v : Pack) := v*v

def diagonal (g : Mesh) (minus : Bool) : Pack :=
  let baseline := total (fun l => square (coef g minus l 0)) (g.L+1)
  let extra := if g.p = 2 then sineSq g * square (coef g minus 1 1) else C 0
  raised t (2*(g.L-1)) * (t*t*baseline + extra)

def binom (k l : ℕ) := (l+k).factorial / (l.factorial * k.factorial)

/-- Coefficients of (u-z)^n/(1-uz)^(n+k+1), scaled by b^(n+l). -/
def rowStep (g : Mesh) (previous : ℕ → ℤ) (n : ℕ) : ℕ → ℤ
  | 0 => (g.a^(n+1) : ℕ)
  | l+1 => g.a * previous (l+1) + g.a * rowStep g previous n l -
      (g.b^2 : ℕ) * previous l

def rowInt (g : Mesh) (k : ℕ) : ℕ → ℕ → ℤ
  | 0 => fun l => (binom k l * g.a^l : ℕ)
  | n+1 => rowStep g (rowInt g k n) n

def big (g : Mesh) := (g.L+g.J).factorial * g.L.factorial

def entry (g : Mesh) (minus : Bool) (m l : ℕ) : Pack :=
  let poly := if l < g.p then C l.factorial * raised t (l-m) else polyLeg g l m
  let f := big g / ((l+m).factorial*l.factorial) * (l-m).factorial
  C f * raised t (g.L-l) * poly * coef g minus l m

def rowSum (g : Mesh) (minus : Bool) (m j : ℕ) : Pack :=
  total (fun l => if m ≤ l then C (rowInt g (2*m) (j-m) (l-m) *
    (g.b^(g.J-j+ (g.L-l)) : ℕ)) * entry g minus m l else C 0) (g.L+1)

def weight (g : Mesh) (m j : ℕ) :=
  (if m = 0 then 1 else 2) * ((j+m).factorial / (j-m).factorial) * (g.b^2 - g.a^2)^(2*m+1)

def scale (g : Mesh) := g.b^(2*(g.L+g.J)+2) * (big g)^2

def correction (g : Mesh) (minus : Bool) (m j : ℕ) :=
  C ((rounded g minus j - tail g minus) * weight g m j) * raised (sineSq g) m *
    square (rowSum g minus m j)

def budget (g : Mesh) (minus : Bool) : Pack :=
  C (tail g minus * scale g) * diagonal g minus +
    total (fun m => total (fun j => if m ≤ j then correction g minus m j else C 0)
      (g.J+1)) (g.J+1)

def certificate (g : Mesh) : Pack :=
  -(budget g false + if g.mixed then budget g true else C 0)

def accepted (g : Mesh) : Bool := good (certificate g) (2*(g.L+g.K)+1)

end Mediation.ArcPoly
