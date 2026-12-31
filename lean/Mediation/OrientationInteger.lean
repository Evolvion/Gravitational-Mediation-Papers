import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Int.Basic

/-! Exact integer trials for the lower orientation thresholds.
The square roots cancel sector by sector. Inputs are arbitrary integer
amplitudes, not trusted approximations to eigenvectors. -/

namespace Mediation.Rigid

structure Grid where
  p : ℕ
  L : ℕ
  M : ℕ
  a : ℕ
  d : ℕ
  N : ℕ
  D : ℕ

abbrev Trial := ℕ → ℕ → ℤ

def isum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => isum f n + f n

/-- Legendre derivative multiplied by d^(2n) n!. -/
def whole (g : Grid) : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _+1 => 0
  | n+1, 0 =>
    (g.a*g.d*(n+1) : ℕ) * whole g n 0 - ((g.d^2 : ℕ) - (g.a^2 : ℕ) : ℤ) * whole g n 1
  | n+1, m+1 =>
    (n+1 : ℕ) * ((g.a*g.d : ℕ) * whole g n (m+1) +
      (g.d^2 * (n+m+1) : ℕ) * whole g n m)

def S (g : Grid) := g.d^(2*g.L+g.M) * g.L.factorial * (g.L+g.M).factorial

def Z (g : Grid) (l m : ℕ) : ℤ :=
  (S g / (g.d^(2*l+m) * l.factorial * (l+m).factorial) : ℕ) * whole g l m

def W (g : Grid) (m : ℕ) := (if m = 0 then 1 else 2) * (g.d^2 - g.a^2)^m

def R (g : Grid) (l m : ℕ) := W g m * (l-m).factorial * (l+m).factorial

def take (g : Grid) (V : Trial) (l m : ℕ) : ℤ :=
  if g.p ≤ l ∧ m ≤ l then V l m else 0

def remove (g : Grid) (V : Trial) (proj : Bool) (l : ℕ) : ℤ :=
  if proj then isum (fun m => R g l m * take g V l m * Z g l m) (g.M+1) else 0

def size (g : Grid) (V : Trial) (proj : Bool) : ℤ :=
  isum (fun l => (g.N^(2*l) : ℕ) *
    ((S g ^ 2 : ℕ) * isum (fun m => R g l m * (take g V l m)^2) (g.M+1) -
      (remove g V proj l)^2)) (g.L+1)

def term (g : Grid) (V : Trial) (proj : Bool) (l m : ℕ) : ℤ :=
  if m ≤ l then (g.D^l : ℕ) *
    ((S g ^ 2 : ℕ) * take g V l m - remove g V proj l * Z g l m) else 0

def product (g : Grid) (V U : Trial) (proj : Bool) : ℤ :=
  isum (fun m => W g m * isum (fun i => term g V true i m *
    isum (fun j => (i+j).factorial * term g U proj j m) (g.L+1)) (g.L+1)) (g.M+1)

def accepts (g : Grid) (V U : Trial) (proj : Bool) : Prop :=
  (707106782*g.N*(S g)^2 : ℕ) * (size g V true + size g U proj) <
    (2*10^9*g.D : ℕ) * product g V U proj

instance (g : Grid) (V U : Trial) (proj : Bool) : Decidable (accepts g V U proj) := by
  unfold accepts
  infer_instance

/-- Each row contains L+1 decimal fields of width 10 in increasing
degree from the right, with a bias of 5·10^9. Rescaling chooses a
useful set of trial amplitudes. Acceptance never relies on the bias,
the precision or how these integers were proposed. -/
def decode (g : Grid) (rows : ℕ → ℕ) (l m : ℕ) : ℤ :=
  (((rows m / 10^(10*l) % 10^10 : ℕ) : ℤ) - 5*10^9) *
    (g.N^(g.L-l) * (g.L.factorial / l.factorial) * g.d^(g.M-m) : ℕ)

end Mediation.Rigid
