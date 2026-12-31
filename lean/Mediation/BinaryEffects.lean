import Mediation.RawPaths
import Mathlib.Tactic.NoncommRing

/-! No projectivity assumption on the binary observables. The square
defect is a sum of two positive sandwiches. -/

noncomputable section
namespace Mediation.Overlap
open scoped Matrix ComplexOrder ComplexConjugate MatrixOrder
open Matrix Mediation.Field
set_option maxHeartbeats 3200000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem half {X : Sq ι} (h : (X + X).PosSemidef) : X.PosSemidef := by
  convert h.smul (by norm_num : (0:ℝ) ≤ 1/2) using 1
  ext i j
  simp [Complex.real_smul]
  ring

omit [DecidableEq ι] in
theorem square {A : Sq ι} (h : A.IsHermitian) : (A*A).PosSemidef := by
  simpa only [h.eq] using posSemidef_conjTranspose_mul_self A

theorem observable {A : Sq ι} (h : A.IsHermitian) (invol : A*A=1) : Binary A := by
  constructor
  · apply half
    convert square (isHermitian_one.add h) using 1
    simp only [add_mul,mul_add,one_mul,mul_one,invol]
    abel
  · apply half
    convert square (isHermitian_one.sub h) using 1
    simp only [sub_mul,mul_sub,one_mul,mul_one,invol]
    abel

omit [Fintype ι] in
theorem hermitian {A : Sq ι} (h : Binary A) : A.IsHermitian := by
  simpa using h.1.isHermitian.sub (isHermitian_one (α:=ℂ) (n:=ι))

theorem defect {A : Sq ι} (h : Binary A) : (1-A*A).PosSemidef := by
  have hh := (h.1.conjTranspose_mul_mul_same (1-A)).add (h.2.conjTranspose_mul_mul_same (1+A))
  rw [h.1.isHermitian.eq,h.2.isHermitian.eq] at hh
  apply half
  convert hh using 1
  noncomm_ring

theorem both {A B : Sq ι} (ha : Binary A) (hb : Binary B) :
    (1+1+(A*B+B*A)).PosSemidef ∧ (1+1-(A*B+B*A)).PosSemidef := by
  have h := (defect ha).add (defect hb)
  constructor
  · convert h.add (square ((hermitian ha).add (hermitian hb))) using 1
    noncomm_ring
  · convert h.add (square ((hermitian ha).sub (hermitian hb))) using 1
    noncomm_ring

def expectation (ρ T : Sq ι) := (ρ*T).trace.re

theorem mean_nonneg {ρ T : Sq ι} (h : ρ.PosSemidef) (ht : T.PosSemidef) :
    0 ≤ expectation ρ T := by
  obtain ⟨B,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [expectation,hb,Matrix.star_eq_conjTranspose,trace_mul_cycle,trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (ht.mul_mul_conjTranspose_same B).trace_nonneg).1

theorem quadratic {ρ T : Sq ι} (h : ρ.PosSemidef) (ht : T.IsHermitian) :
    4*|expectation ρ T| ≤ expectation ρ (T*T) + 4*ρ.trace.re := by
  have hu := mean_nonneg h (square (ht.sub (isHermitian_one.add isHermitian_one)))
  have hl := mean_nonneg h (square (ht.add (isHermitian_one.add isHermitian_one)))
  simp only [expectation,sub_mul,mul_sub,add_mul,mul_add,Matrix.one_mul,Matrix.mul_one,
    Matrix.trace_add,Matrix.trace_sub,Complex.add_re,Complex.sub_re] at hu hl ⊢
  cases le_total 0 (ρ*T).trace.re with
  | inl hp => rw [abs_of_nonneg hp]; linarith
  | inr hn => rw [abs_of_nonpos hn]; linarith

end Mediation.Overlap
