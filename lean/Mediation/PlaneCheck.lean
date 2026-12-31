import Mediation.CellChecked

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Real interfaces for the finite-corner certificates of Paper II.
Both tests operate on the same integer lattice, and both use the same
common-offset Fourier average. All weights and all comparison margins
are explicit. -/

open Mediation.Cell (site cubic indices pop splineError)

def spectrum (n : ℤ) (s : Finset ℤ) (A : ℤ → ℝ) (ν : ℝ) : ℂ :=
  ∫ σ : ℝ, (cubic σ:ℂ) * ∑ j ∈ s, (A j:ℂ) * rot (-ν) (site n j σ)

def grid (n m : ℤ) := Finset.Ico (-m) (m+n)
def middle (n m : ℤ) := Finset.Ico (-m+n) m
def centers (n : ℤ) := Finset.Ico (-n) (2*n)
def coherenceSq (q v : ℝ) := 4*pop q*(1-pop q)*v^2

namespace ScalarTest
variable (n m : ℤ) (F g : ℤ → ℝ) (q : ℝ)

def z (j : ℤ) := pop q*F j-(1-pop q)*F (j-n)
def edge (j : ℤ) := F j/(g j+g (j+n))
def O (j : ℤ) := 2*g j*edge n F g j*edge n F g (j-n)
def D (j : ℤ) := edge n F g j*(z n F q j + z n F q (j+n))
def Z := ∑ j ∈ grid n m, z n F q j ^ 2/g j
def W := ∑ j ∈ indices m, F j*edge n F g j

end ScalarTest

structure ScalarTest (ω h : ℝ) (n m : ℤ) (F g : ℤ → ℝ) (q v I : ℝ) : Prop where
  step : 0 < n
  off : ∀ j ∉ indices m, F j = 0
  pos : ∀ j ∈ grid n m, 0 < g j
  mass : ∑ j ∈ grid n m, g j = 1
  live : 0 < coherenceSq q v
  bound : ∀ ν : ℝ, ω ≤ ν →
    let κ := 1-3*(splineError h n+I)
    let e := coherenceSq q v
    let B := κ-2*e*ScalarTest.W n m F g
    let o := ‖spectrum n (middle n m) (ScalarTest.O n F g) (2*ν)‖
    let d := ‖spectrum n (indices m) (ScalarTest.D n F g q) ν‖
    0 < B ∧ o + d^2/B ≤ (κ-ScalarTest.Z n m F g q)/e-ScalarTest.W n m F g

structure Triple where
  x : ℝ
  y : ℝ
  c : ℝ
  d : ℝ
  α : ℝ

namespace Triple
variable (b : Triple) (q e : ℝ)

def s := pop q*b.x
def t := (1-pop q)*b.y
def z := pop q*b.y-(1-pop q)*b.x
def det := b.s q*b.t q-b.d^2
def T := b.s q+b.t q+b.c
def Δ := b.det q+b.c*b.T q
def h₁ := ((b.t q+b.c)*b.x-b.d*b.y)/b.Δ q
def h₂ := ((b.s q+b.c)*b.y-b.d*b.x)/b.Δ q
def v₁ := ((b.t q+b.c)*b.x+b.d*b.y)/b.Δ q
def v₂ := ((b.s q+b.c)*b.y+b.d*b.x)/b.Δ q

def Tz := b.s q+b.t q+(b.z q)^2/b.c
def base := b.α*b.T q + (b.Tz q+e*(b.x*b.h₁ q+b.y*b.h₂ q))/b.α
def Z := (b.Tz q-2*b.d)/b.α
def Y := e*(b.x*b.v₁ q+b.y*b.v₂ q+2*b.c*b.v₁ q*b.v₂ q)/b.α
def D := √e/b.α * (|b.x+(b.z q-b.c)*b.v₁ q|+|b.y-(b.z q+b.c)*b.v₂ q|)
def C₁ := (b.c+|b.z q|)^2*b.det q/
  (b.c*b.α*(b.det q+b.c*(if 0 ≤ b.z q then b.s q else b.t q)))
def C₂ := 4*b.det q/(b.α*(b.s q+b.t q+2*b.d))
def O := 2*((b.α-1/b.α)*b.d+e*b.c*b.h₁ q*b.h₂ q/b.α)

def empty : Triple := ⟨0,0,0,0,1⟩
structure Active (b : Triple) (q : ℝ) : Prop where
  x : 0 < b.x
  y : 0 < b.y
  c : |b.z q| ≤ b.c
  d : 0 ≤ b.d
  α : 1 ≤ b.α
  det : 0 < b.det q
  h₁ : 0 ≤ b.h₁ q
  h₂ : 0 ≤ b.h₂ q

end Triple

namespace MatrixTest
variable (n m : ℤ) (F : ℤ → ℝ) (b : ℤ → Triple) (q e : ℝ)

def tail := (∑ j ∈ indices m, F j) - ∑ j ∈ centers n, ((b j).x+(b j).y)
def base := ∑ j ∈ centers n, (b j).base q e
def Z := ∑ j ∈ centers n, (b j).Z q
def Y := ∑ j ∈ centers n, (b j).Y q e
def D := ∑ j ∈ centers n, (b j).D q e
def C₁ := ∑ j ∈ centers n, (b j).C₁ q
def C₂ := ∑ j ∈ centers n, (b j).C₂ q
def O (j : ℤ) := (b j).O q e
def envelope := ∑ j ∈ centers n, |O b q e j|
def A (h I : ℝ) := 2-3*(splineError h n+I)-3*tail n m F b-base n b q e
def B (η : ℝ) := Z n b q-Y n b q e/(1-η)-envelope n b q e
def τ (η : ℝ) := η-(D n b q e)^2/(C₁ n b q*B n b q e η)

end MatrixTest

structure MatrixTest (ω h : ℝ) (n m : ℤ) (F : ℤ → ℝ) (b : ℤ → Triple)
    (q v I e η : ℝ) : Prop where
  step : 0 < n
  off : ∀ j ∉ indices m, F j = 0
  cut : ∀ j ∉ centers n, b j = Triple.empty
  active : ∀ j ∈ centers n, b j = Triple.empty ∨ (b j).Active q
  cover : ∀ j : ℤ, (b j).y+(b (j+n)).x ≤ F j
  pop : 0 < q
  live : 0 < e
  lower : coherenceSq q v ≤ e
  upper : e ≤ 4*Cell.pop q*(1-Cell.pop q)
  tilt : 0 < η ∧ η < 1
  c₁ : 0 < MatrixTest.C₁ n b q
  c₂ : 0 < MatrixTest.C₂ n b q
  level : 0 < MatrixTest.A n m F b q e h I
  gap : 0 < MatrixTest.B n b q e η
  loss : 0 < MatrixTest.τ n b q e η
  bound : ∀ ν : ℝ, ω ≤ ν →
    ‖spectrum n (centers n) (MatrixTest.O b q e) (2*ν)‖^2 ≤
      4*MatrixTest.A n m F b q e h I*MatrixTest.C₂ n b q*MatrixTest.τ n b q e η

end Mediation.Planes
