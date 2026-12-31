import Mediation.Witness
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! Paper III. A local channel is specified by its values on number-basis
matrix units. Complete positivity is imposed on every finite truncation.
The environment in the isometry realization may be infinite-dimensional. -/

noncomputable section
namespace Mediation.Fock
open scoped InnerProductSpace ComplexOrder ComplexConjugate Matrix
open Matrix Mediation.Field Finset
set_option maxHeartbeats 1500000

def trunc (Y : ℕ → ℕ → Sq Bit) (n : ℕ) : Pair (Fin n) Bit :=
  Matrix.of fun p q => Y p.1 q.1 p.2 q.2

structure Channel where
  block : ℕ → ℕ → Sq Bit
  cp : ∀ n, (trunc block n).PosSemidef
  tp : ∀ i j, (block i j).trace = if i=j then 1 else 0

def isometric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : ℕ → Bit → E)
    (hv : ∀ i j, ∑ a, ⟪v j a,v i a⟫_ℂ = if i=j then 1 else 0) : Channel where
  block i j := Matrix.of fun a b => ⟪v j b,v i a⟫_ℂ
  cp n := (Matrix.posSemidef_gram ℂ (fun p : Fin n × Bit => v p.1 p.2)).transpose
  tp i j := hv i j

variable (A : Channel)

theorem block_positive (i : ℕ) : (A.block i i).PosSemidef :=
  (A.cp (i+1)).submatrix (fun a => (⟨i, by omega⟩,a))

theorem block_flip (i j : ℕ) (a b : Bit) :
    conj (A.block j i b a) = A.block i j a b :=
  (A.cp (i+j+1)).isHermitian.apply (⟨i,by omega⟩,a) (⟨j,by omega⟩,b)

def population (i : ℕ) (a : Bit) : ℝ := (A.block i i a a).re

def response (i : ℕ) := population A i 1

def vacuum := response A 0

theorem population_nonneg (i : ℕ) (a : Bit) : 0 ≤ population A i a :=
  (Complex.nonneg_iff.mp (block_positive A i).diag_nonneg).1

theorem population_real (i : ℕ) (a : Bit) : A.block i i a a = population A i a := by
  exact Complex.ext rfl (Complex.nonneg_iff.mp (block_positive A i).diag_nonneg).2.symm

theorem block_trace (i : ℕ) : A.block i i 0 0 + A.block i i 1 1 = 1 := by
  rw [← Matrix.trace_fin_two,A.tp,ite_eq_left rfl]

theorem population_sum (i : ℕ) : population A i 0 + population A i 1 = 1 := by
  simpa only [population,Complex.add_re,Complex.one_re] using congrArg Complex.re (block_trace A i)

theorem response_nonneg (i : ℕ) : 0 ≤ response A i := population_nonneg A i 1

theorem response_le_one (i : ℕ) : response A i ≤ 1 := by
  unfold response
  linarith only [population_nonneg A i 0,population_sum A i]

theorem entry_bound (i j : ℕ) (a b : Bit) :
    ‖A.block i j a b‖^2 ≤ population A i a * population A j b := by
  let p : Fin (i+j+1) × Bit := (⟨i,by omega⟩,a)
  let q : Fin (i+j+1) × Bit := (⟨j,by omega⟩,b)
  exact off_diagonal ((A.cp (i+j+1)).submatrix ![p,q])

def mass (X : Sq Bit) := ∑ p : Bit × Bit, ‖X p.1 p.2‖^2

theorem mass_le_one (i j : ℕ) : mass (A.block i j) ≤ 1 := by
  have hn (k : ℕ) : ∑ a, population A k a = 1 := by
    rw [Fin.sum_univ_two,population_sum]
  apply (sum_le_sum (s:=univ) (fun (p : Bit × Bit) _ => entry_bound A i j p.1 p.2)).trans
  simp only [Fintype.sum_prod_type,← mul_sum,hn,mul_one,le_refl]

/-- Trace preservation makes the two diagonal magnitudes equal on a
traceless matrix unit. The response on just one output component controls
the full Frobenius norm. -/
theorem mass_off {i j : ℕ} (h : i ≠ j) :
    mass (A.block i j) ≤ response A i + response A j := by
  have ht := A.tp i j
  rw [Matrix.trace_fin_two,ite_eq_right h,add_eq_zero_iff_eq_neg] at ht
  simp only [mass,Fintype.sum_prod_type,Bit,Fin.sum_univ_two,ht,norm_neg,response]
  have hi := population_sum A i
  have hj := population_sum A j
  linarith only [entry_bound A i j 0 1,entry_bound A i j 1 0,entry_bound A i j 1 1,
    congrArg (· * population A j 1) hi,congrArg (· * population A i 1) hj]

end Mediation.Fock
