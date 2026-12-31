import Mediation.BellBound
import Mathlib.Data.Fin.VecNotation

/-!
Direct contraction of the real part of the six-branch output.
All four observables are real symmetric, so the imaginary part drops out.
-/
noncomputable section
namespace Mediation.Bell
open Real

set_option maxHeartbeats 4200000

abbrev Two := Fin 2 → Fin 2 → ℝ
abbrev Three := Fin 3 → Fin 3 → ℝ
abbrev Kernel := Fin 2 → Fin 3 → Fin 2 → Fin 3 → ℝ

def Z : Two := ![![1,0], ![0,-1]]
def X : Two := ![![0,1], ![1,0]]
def Bob (t b : ℝ) : Three :=
  ![![-t,b/2,b/2], ![b/2,(t-1)/2,(t+1)/2], ![b/2,(t+1)/2,(t-1)/2]]

def Binary {n : ℕ} (f : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, f i j = f j i) ∧ ∀ i j, ∑ k, f i k * f k j = if i=j then 1 else 0

theorem observables (t : ℝ) (ht : 2*t^2=1) :
    Binary Z ∧ Binary X ∧ Binary (Bob t 1) ∧ Binary (Bob t (-1)) := by
  have B (b : ℝ) (hb : b^2=1) : Binary (Bob t b) := by
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, Bob] <;> linarith
  refine ⟨?_, ?_, B 1 (by norm_num), B (-1) (by norm_num)⟩
  all_goals
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two, X, Z]

def amp (a b t : ℝ) (i : Fin 2) (j : Fin 3) : ℝ :=
  ![a,b] i * ![a,b*t,b*t] j

theorem norm_input (a b t : ℝ) (ha : a^2=1/6) (hb : b^2=5/6) (ht : 2*t^2=1) :
    ∑ i, ∑ j, (amp a b t i j)^2 = 1 := by
  simp [Fin.sum_univ_three, Fin.sum_univ_two, amp, mul_pow, ha, hb,
    show t^2=1/2 by linarith]
  norm_num

def output (a b t : ℝ) (G : Kernel) : Kernel :=
  fun i j r s => amp a b t i j * amp a b t r s * G i j r s

def chsh (R : Kernel) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ r, ∑ s, R i j r s *
     (Z i r * (Bob t 1 j s + Bob t (-1) j s) +
      X i r * (Bob t 1 j s - Bob t (-1) j s))

theorem contract (G : Kernel) (hs : ∀ i j r s, G i j r s = G r s i j)
    (hd : ∀ i j, G i j i j = 1)
    (a b t : ℝ) :
    chsh (output a b t G) t = 2 *
    (-t*a^4 + t*a^2*b^2 + (a^2*b^2-b^4)*t^2*(t-1)
     + (a^2*b^2*G 0 1 0 2 - b^4*G 1 1 1 2)*t^2*(t+1)
     + a^2*b^2*t*(G 0 0 1 1+G 0 0 1 2+G 0 1 1 0+G 0 2 1 0)) := by
  simp [chsh, output, Fin.sum_univ_three, Fin.sum_univ_two, Z, X, Bob, amp, hd]
  rw [hs 0 2 0 1, hs 1 2 1 1, hs 1 1 0 0, hs 1 2 0 0,
    hs 1 0 0 1, hs 1 0 0 2]
  ring

def ax (L : ℝ) : Fin 2 → ℝ := ![0,L]
def byPath (L δ : ℝ) : Fin 3 → ℝ := ![0,L+δ/2,L-δ/2]

def dephase (C k dx dy : ℝ) :=
  exp (-(C/2 * (dx^2+dy^2+2*k*dx*dy)))

def kernel (C k L δ : ℝ) : Kernel :=
  fun i j r s => dephase C k (ax L i-ax L r) (byPath L δ j-byPath L δ s) *
    cos (k*(ax L i*byPath L δ j-ax L r*byPath L δ s))

theorem symm (C k L δ : ℝ) (i j r s) :
    kernel C k L δ i j r s = kernel C k L δ r s i j := by
  unfold kernel dephase
  congr 1
  · congr 1
    ring
  · rw [← cos_neg (k*(ax L i*byPath L δ j-ax L r*byPath L δ s))]
    congr 1
    ring

theorem diag (C k L δ : ℝ) (i j) : kernel C k L δ i j i j = 1 := by
  simp [kernel, dephase]

end Mediation.Bell
