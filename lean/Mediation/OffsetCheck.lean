import Mediation.PlaneCheck

/-! Exact rational Fourier tests for Paper II. The integer arrays already
include the common scale Q. A failed test provides no conclusion. The
fuel counts interval acceptances and refinements, not frequency points. -/

namespace Mediation.Planes.Offset

def sample (lo hi : ℤ) (A : ℤ → ℤ) : List ℤ :=
  (List.range (hi-lo).toNat).map fun i : ℕ => A (lo+i)

def mass (v : List ℤ) : ℤ := (v.map abs).sum

def diff (v : List ℤ) : List ℤ := (v ++ [0]).zipWith (· - ·) (0::v)

def moment (v : List ℤ) : ℤ :=
  (v.mapIdx fun i x => |x| * ((i:ℤ)-(v.length/2:ℕ))^2).sum

structure Series where
  re : ℚ
  im : ℚ
  nextRe : ℚ
  nextIm : ℚ

def taylor (y : ℚ) : ℕ → Series
  | 0 => ⟨0,0,1,0⟩
  | k+1 =>
    let t := taylor y k
    ⟨t.re+t.nextRe,t.im+t.nextIm,-y*t.nextIm/(k+1),y*t.nextRe/(k+1)⟩

def phase (Q : ℕ) (y : ℚ) : ℤ × ℤ :=
  let t := taylor y 40
  (⌊t.re * Q⌋,⌊t.im * Q⌋)

def step (Q : ℕ) (u z : ℤ × ℤ) (v : ℤ) : ℤ × ℤ :=
  ((z.1*u.1-z.2*u.2)/(Q:ℤ)+v,(z.1*u.2+z.2*u.1)/(Q:ℤ))

def horner (Q : ℕ) (v : List ℤ) (y : ℚ) := v.foldl (step Q (phase Q y)) (0,0)

def charge (Q : ℕ) (m : ℤ) (l : ℕ) : ℤ :=
  2 * (l:ℤ) * (2 - (-(4*m))/(Q:ℤ))

def modulus (z : ℤ × ℤ) : ℤ := (Nat.sqrt (z.1^2+z.2^2).toNat:ℤ)+1

structure Table where
  values : List ℤ
  total : ℤ
  first : ℤ
  second : ℤ
  weight : ℤ
  len : ℕ

def table (v : List ℤ) : Table :=
  let d := diff v
  ⟨v,mass v,mass d,mass (diff d),moment v,v.length⟩

def tail (Q : ℕ) (n : ℤ) (t : Table) (w : ℚ) : ℚ :=
  (min (t.total:ℚ) (min ((n:ℚ)*t.first/w) ((n:ℚ)^2*t.second/w^2)) + t.len) / Q

def endpoint (Q : ℕ) (n : ℤ) (t : Table) (w : ℚ) : ℚ :=
  let z := horner Q t.values (w/n)
  ((modulus z + charge Q t.total t.len : ℤ):ℚ)/Q

def chord (Q : ℕ) (n : ℤ) (t : Table) (w δ : ℚ) : ℚ :=
  max (endpoint Q n t w) (endpoint Q n t (w+δ)) +
    δ^2*t.weight/(8*Q*n^2) + (t.len:ℚ)/Q

def bound (Q : ℕ) (n : ℤ) (t : Table) (w δ : ℚ) : ℚ :=
  let b := tail Q n t w
  if w+δ > 2*n then b else min b (chord Q n t w δ)

def scan (terminal : ℚ → Bool) (accept : ℚ → ℚ → Bool) (cap : ℚ) :
    ℕ → ℚ → ℚ → Bool
  | 0,_,_ => false
  | m+1,w,δ =>
    if terminal w then true
    else if w > cap ∨ δ < 1/32 then false
    else if accept w δ then scan terminal accept cap m (w+δ) (min (2*δ) 8)
    else scan terminal accept cap m w (δ/2)

def scalar (Q : ℕ) (n : ℤ) (O D : List ℤ) (low den limit : ℚ) (fuel : ℕ) : Bool :=
  let o := table O
  let d := table D
  scan (fun w => decide (tail Q n o (2*w) + (tail Q n d w)^2/den < limit))
    (fun w δ => decide (bound Q n o (2*w) (2*δ) + (bound Q n d w δ)^2/den < limit))
    n fuel low 4

def matrix (Q : ℕ) (n : ℤ) (O : List ℤ) (low limit : ℚ) (fuel : ℕ) : Bool :=
  let o := table O
  scan (fun w => decide ((tail Q n o w)^2 < limit))
    (fun w δ => decide ((bound Q n o w δ)^2 < limit)) (2*n) fuel low 4

end Mediation.Planes.Offset
