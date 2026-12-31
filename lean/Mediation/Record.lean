import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
Fixed basis order 00,01,10,11. Amplitudes need not be normalized.
A diagonal Kraus operator acts by entrywise multiplication.
-/
noncomputable section
namespace Mediation.Record
open ComplexConjugate
set_option maxHeartbeats 1600000

structure Four where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ

def apply (x y : Four) : Four := ⟨x.a*y.a, x.b*y.b, x.c*y.c, x.d*y.d⟩
def rectangle (x : Four) := x.a * x.d * conj (x.b * x.c)
def twist (x : Four) : ℝ := (rectangle x).im
def RealPhase (x : Four) : Prop := twist x = 0

def evenMass (x : Four) := Complex.normSq x.a + Complex.normSq x.d
def oddMass (x : Four) := Complex.normSq x.b + Complex.normSq x.c
def mass (x : Four) := evenMass x + oddMass x

def mA (x : Four) := 2 * (conj x.a * x.c + conj x.b * x.d)
def nA (x : Four) := 2 * (conj x.a * x.c - conj x.b * x.d)
def mB (x : Four) := 2 * (conj x.a * x.b + conj x.c * x.d)
def nB (x : Four) := 2 * (conj x.a * x.b - conj x.c * x.d)

-- These real parts are XI, IX. The imaginary parts of nA and nB are YZ and ZY.
def hA (x : Four) (u v : ℝ) := u * (mA x).re - v * (nA x).im
def hB (x : Four) (u v : ℝ) := v * (mB x).re - u * (nB x).im
def iA (x : Four) (u v : ℝ) := u * (mA x).im + v * (nA x).re
def iB (x : Four) (u v : ℝ) := v * (mB x).im + u * (nB x).re
def read (x : Four) := (hA x 1 1 + hB x 1 1) / 2

theorem product_real (a b c d : ℂ) :
    RealPhase ⟨a*c,a*d,b*c,b*d⟩ := by
  have he : rectangle ⟨a*c,a*d,b*c,b*d⟩ =
      (a*b*c*d) * conj (a*b*c*d) := by
    simp only [rectangle, map_mul]
    ring
  unfold RealPhase twist
  rw [he, Complex.mul_conj, Complex.ofReal_im]

theorem real_coeff (a b c d : ℝ) :
    RealPhase ⟨a,b,c,d⟩ := by
  simp [RealPhase, twist, rectangle]

theorem rectangle_apply (x y : Four) :
    rectangle (apply x y) = rectangle x * rectangle y := by
  simp only [apply, rectangle, map_mul]
  ring

theorem preserves {x y : Four} (hx : RealPhase x) (hy : RealPhase y) :
    RealPhase (apply x y) := by
  unfold RealPhase twist at *
  rw [rectangle_apply, Complex.mul_im, hx, hy, zero_mul, mul_zero, add_zero]

theorem record_path (xs : List Four) (x : Four) (hx : RealPhase x)
    (hxs : ∀ y ∈ xs, RealPhase y) :
    RealPhase (xs.foldl apply x) := by
  induction xs generalizing x with
  | nil => exact hx
  | cons y ys ih =>
      apply ih (apply x y) (preserves hx (hxs y (by simp)))
      exact fun z hz => hxs z (by simp [hz])

-- Exact polynomial identity. There is no assumption of real amplitudes.
theorem four_identity (x : Four) (u v : ℝ) :
    hA x u v ^ 2 + iA x u v ^ 2 + hB x u v ^ 2 + iB x u v ^ 2 =
      4 * (u^2 + v^2) * evenMass x * oddMass x + 32 * u * v * twist x := by
  simp [hA, iA, hB, iB, mA, mB, nA, nB, twist, rectangle, evenMass,
    oddMass, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem weighted (x : Four) (u v t s : ℝ) :
    (t * hA x u v + s * hB x u v)^2 ≤
      (t^2+s^2) * ((u^2+v^2) * mass x ^ 2 + 32*u*v*twist x) := by
  have h : (u^2+v^2) * mass x ^ 2 + 32*u*v*twist x =
      hA x u v ^ 2 + iA x u v ^ 2 + hB x u v ^ 2 + iB x u v ^ 2 +
      (u^2+v^2)*(evenMass x-oddMass x)^2 := by
    rw [four_identity, mass]
    ring
  rw [h]
  have h1 : 0 ≤ (t^2+s^2) *
      (iA x u v ^ 2 + iB x u v ^ 2 + (u^2+v^2)*(evenMass x-oddMass x)^2) := by
    positivity
  linarith only [h1, sq_nonneg (s*hA x u v-t*hB x u v)]

theorem phase_bound (x : Four) : read x ^ 2 ≤ mass x ^ 2 + 16 * twist x := by
  unfold read
  linarith only [weighted x 1 1 1 1]

theorem abs_le_mass (x : Four) (hx : RealPhase x) : |read x| ≤ mass x := by
  have hs : read x ^ 2 ≤ mass x ^ 2 := by
    have := phase_bound x
    rw [show twist x = 0 from hx, mul_zero, add_zero] at this
    exact this
  have h : 0 ≤ mass x := by
    unfold mass evenMass oddMass
    exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  exact le_of_sq_le_sq (by simpa only [sq_abs] using hs) h

/-- An outcome set may be a preselected herald. Its normalization is on the right. -/
theorem finite_records {ι : Type*} (F : Finset ι) (x : ι → Four)
    (h : ∀ i ∈ F, RealPhase (x i)) :
    |∑ i ∈ F, read (x i)| ≤ ∑ i ∈ F, mass (x i) := by
  exact (Finset.abs_sum_le_sum_abs _ F).trans (Finset.sum_le_sum
    (fun i hi => abs_le_mass (x i) (h i hi)))

theorem robust {m r e : ℝ} (h : |r| ≤ 1) (herror : |m-r| ≤ e) : |m| ≤ 1+e := by
  calc |m| = |r+(m-r)| := by ring_nf
       _ ≤ |r| + |m-r| := abs_add_le _ _
       _ ≤ 1+e := add_le_add h herror

def coherent (u v : ℝ) : Four :=
  ⟨1/2, (↑u - ↑v * Complex.I)/2, (↑u - ↑v * Complex.I)/2, 1/2⟩

theorem coherent_response (u v : ℝ) (h : u^2+v^2=1) :
    mass (coherent u v) = 1 ∧ read (coherent u v) = u+v ∧
    16*twist (coherent u v) = 2*u*v := by
  simp [coherent, mass, evenMass, oddMass, read, hA, hB, mA, nA, mB, nB, twist,
    rectangle, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  constructor
  · linarith
  · constructor <;> ring

end Mediation.Record
