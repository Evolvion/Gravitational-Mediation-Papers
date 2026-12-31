import Mediation.Squeezed

/-! Rotating Alice's qubit and conjugately rotating Bob's qubit preserves
the Bell score. Thus the vacuum basis used in the upper bound exists for
every pair of channels, even with a degenerate vacuum output. -/

noncomputable section
namespace Mediation.Fock
open scoped Matrix ComplexOrder Kronecker
open Matrix Mediation.Field Finset
set_option maxHeartbeats 2400000

abbrev BasisChange := Matrix.unitaryGroup Bit ℂ

theorem unitary_left (U : BasisChange) : (U.val)ᴴ * U.val = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.property

theorem unitary_right (U : BasisChange) : U.val * (U.val)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.property

def partner (U : BasisChange) : BasisChange :=
  ⟨U.valᴴᵀ, Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose,show U.valᴴᵀᴴ = U.valᵀ by
        ext i j; simp, ← Matrix.transpose_mul,unitary_right,Matrix.transpose_one])⟩

def turn (A : Channel) (U : BasisChange) : Channel where
  block i j := U.valᴴ * A.block i j * U.val
  cp n := by
    let V := (1 : Sq (Fin n)) ⊗ₖ U.val
    convert (A.cp n).conjTranspose_mul_mul_same V using 1
    ext ⟨i,a⟩ ⟨j,b⟩
    rw [show V = (1 : Sq (Fin n)) ⊗ₖ U.val from rfl,conjTranspose_kronecker,
      conjTranspose_one,Matrix.mul_assoc]
    simp [trunc,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite]
    ring
  tp i j := by
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,unitary_right,Matrix.one_mul,A.tp]

theorem turn_twice (A : Channel) (U V : BasisChange) :
    turn A (U*V) = turn (turn A U) V := by
  have he (i j) : (turn A (U*V)).block i j = (turn (turn A U) V).block i j := by
    change (U.val*V.val)ᴴ * A.block i j * (U.val*V.val) =
      V.valᴴ * (U.valᴴ * A.block i j * U.val) * V.val
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  exact Channel.mk.injEq _ _ _ _ _ _ |>.mpr (funext fun i => funext (he i))

theorem invariant_contraction (A B : Channel) (U : BasisChange) (i j : ℕ) :
    contraction ((turn A U).block i j) ((turn B (partner U)).block i j) =
      contraction (A.block i j) (B.block i j) := by
  rw [contraction_trace,contraction_trace]
  change ((U.valᴴ * A.block i j * U.val) * (U.valᴴᵀᴴ * B.block i j * U.valᴴᵀ)ᵀ).trace = _
  rw [show U.valᴴᵀᴴ = U.valᵀ by ext i j; simp,transpose_mul,transpose_mul,
    transpose_transpose,transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U.val,unitary_right,Matrix.one_mul,
    Matrix.trace_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc,unitary_right,Matrix.mul_one]

theorem invariant_score (A B : Channel) (U : BasisChange) (q : ℝ) :
    score (turn A U) (turn B (partner U)) q = score A B q := by
  simp only [score,weighted,shell,term,invariant_contraction]

def swap : BasisChange := ⟨Matrix.of ![![0,1],![1,0]],
  Matrix.mem_unitaryGroup_iff.mpr (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_eq_conjTranspose,Matrix.mul_apply,
      Bit,Fin.sum_univ_two])⟩

theorem diagonalize (A : Channel) : ∃ U, VacuumBasis (turn A U) := by
  have hh := (block_positive A 0).isHermitian
  let U := hh.eigenvectorUnitary
  have he : (turn A U).block 0 0 = diagonal (RCLike.ofReal ∘ hh.eigenvalues) := by
    change U.valᴴ * A.block 0 0 * U.val = _
    have he := hh.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at he
    simpa [U,Matrix.star_eq_conjTranspose] using he
  have hz : (turn A U).block 0 0 0 1 = 0 := by rw [he]; exact diagonal_apply_ne _ (by decide)
  by_cases h : vacuum (turn A U) ≤ 1/2
  · exact ⟨U,hz,h⟩
  refine ⟨U*swap,?_⟩
  rw [turn_twice]
  have hs : (turn (turn A U) swap).block 0 0 0 1 = (turn A U).block 0 0 1 0 ∧
      (turn (turn A U) swap).block 0 0 1 1 = (turn A U).block 0 0 0 0 := by
    change (swap.valᴴ * (turn A U).block 0 0 * swap.val) 0 1 = _ ∧
      (swap.valᴴ * (turn A U).block 0 0 * swap.val) 1 1 = _
    simp [swap,Matrix.mul_apply,Bit,Fin.sum_univ_two]
  refine ⟨by rw [hs.1,he]; exact diagonal_apply_ne _ (by decide),?_⟩
  unfold vacuum response population at h ⊢
  rw [hs.2]
  have hp := population_sum (turn A U) 0
  unfold population at hp
  linarith

end Mediation.Fock
