import Mediation.PlaneCheck

/-! Executable common-offset Gaussian nodes for Paper II. The two
integer units serve different purposes. Thirty decimal places are used
internally in powers and twenty-four in the final lattice. -/

namespace Mediation.Band
open Mediation.Planes

def Q : ℕ := 10^24
def P : ℕ := 10^30
def πhi : ℚ := 314159265358979323847/10^20
def rate : ℚ := 37/250

def taylor (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => taylor x n + (-x)^n/n.factorial

def seed (x : ℚ) : ℕ := ⌊taylor x 32 * P⌋₊ - 1
def height (d : ℚ) : ℕ := Nat.sqrt ⌊d/πhi*P^2⌋₊

def raise (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => P
  | n+1,j =>
    let r := raise b n (j/2)
    if j%2 = 0 then r*r/P else r*r*b/(P*P)

/-- The fixed depth is expanded once so the kernel need not unfold
a recursive call at each digit. The equality is proved in BandFast. -/
def stepPow (b r j : ℕ) :=
  bif Nat.beq (j.mod 2) 0 then (r.mul r).div P else ((r.mul r).mul b).div (P.mul P)

def expansion (b j : ℕ) : ℕ :=
  let v0 := P
  let v1 := stepPow b v0 (j.div 134217728)
  let v2 := stepPow b v1 (j.div 67108864)
  let v3 := stepPow b v2 (j.div 33554432)
  let v4 := stepPow b v3 (j.div 16777216)
  let v5 := stepPow b v4 (j.div 8388608)
  let v6 := stepPow b v5 (j.div 4194304)
  let v7 := stepPow b v6 (j.div 2097152)
  let v8 := stepPow b v7 (j.div 1048576)
  let v9 := stepPow b v8 (j.div 524288)
  let v10 := stepPow b v9 (j.div 262144)
  let v11 := stepPow b v10 (j.div 131072)
  let v12 := stepPow b v11 (j.div 65536)
  let v13 := stepPow b v12 (j.div 32768)
  let v14 := stepPow b v13 (j.div 16384)
  let v15 := stepPow b v14 (j.div 8192)
  let v16 := stepPow b v15 (j.div 4096)
  let v17 := stepPow b v16 (j.div 2048)
  let v18 := stepPow b v17 (j.div 1024)
  let v19 := stepPow b v18 (j.div 512)
  let v20 := stepPow b v19 (j.div 256)
  let v21 := stepPow b v20 (j.div 128)
  let v22 := stepPow b v21 (j.div 64)
  let v23 := stepPow b v22 (j.div 32)
  let v24 := stepPow b v23 (j.div 16)
  let v25 := stepPow b v24 (j.div 8)
  let v26 := stepPow b v25 (j.div 4)
  let v27 := stepPow b v26 (j.div 2)
  let v28 := stepPow b v27 (j.div 1)
  v28

structure Nodes where
  a : ℕ
  w : ℕ
  b : ℕ
  z : ℕ

namespace Nodes
variable (v : Nodes)

def make (d : ℚ) : Nodes := ⟨d.num.toNat,d.den,seed (d/4),height d⟩
def poly (t : ℕ) := ((Nat.mul 6 (Nat.pow v.w 2)).add ((Nat.mul 2 v.a).mul v.w)).sub
  ((Nat.pow v.a 2).mul t)
def value (t : ℕ) := (((Q.mul v.z).mul (expansion v.b t)).mul (v.poly t)).div
  ((Nat.mul 6 (Nat.pow v.w 2)).mul (Nat.pow P 2))
def sample (m : ℕ) (j : ℤ) :=
  if - (m:ℤ) ≤ j ∧ j < m then v.value ((2*j+1).natAbs^2) else 0

end Nodes

structure Line where
  h : ℚ
  n : ℕ
  m : ℕ

namespace Line
variable (p : Line)

def d := p.h/p.n^2
def nodes := Nodes.make p.d
def F := p.nodes.sample p.m
def check : Bool := decide (0 < p.h ∧ p.h ≤ 25 ∧ 0 < p.n ∧ 0 < p.m ∧ p.m ≤ 8192 ∧
  p.d ≤ 1/100 ∧ 144 ≤ (2*(p.m:ℚ)-1)^2 * p.d ∧ (2*(p.m:ℚ))^2 * p.d ≤ 200)
def attenuation := ((seed (2*rate*p.h/8)+3:ℕ) / (P:ℚ))^8

end Line

end Mediation.Band
