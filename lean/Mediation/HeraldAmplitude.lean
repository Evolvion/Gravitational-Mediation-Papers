import Mediation.HeraldPhysical

/-! A pure state is represented by its two-by-two amplitude matrix.
The squared norm is the trace. The pure concurrence cost transforms
by the two local absolute determinants. -/

noncomputable section
namespace Mediation.Herald
open Matrix Set
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

def flat (A : Local) (i : Basis) := A i.1 i.2
def projector (A : Local) : Native := vecMulVec (flat A) (star (flat A))
def mass (A : Local) : ℝ := (projector A).trace.re
def cost (A : Local) : ℝ := 2*‖A.det‖

theorem projector_apply (A : Local) (i j : Basis) :
    projector A i j = A i.1 i.2 * conj (A j.1 j.2) := rfl

theorem projector_pos (A : Local) : (projector A).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

theorem mass_trace (A : Local) : (projector A).trace = (mass A:ℂ) := by
  exact Complex.ext rfl (Complex.nonneg_iff.mp (projector_pos A).trace_nonneg).2.symm

theorem mass_nonneg (A : Local) : 0 ≤ mass A :=
  (Complex.nonneg_iff.mp (projector_pos A).trace_nonneg).1

theorem mass_gram (A : Local) : (A*Aᴴ).trace = (mass A:ℂ) := by
  rw [← mass_trace]
  simp [Matrix.trace,projector_apply,Fintype.sum_prod_type,Matrix.mul_apply]

theorem mass_entries (A : Local) :
    mass A = ∑ i, ∑ j, ‖A i j‖^2 := by
  unfold mass
  rw [Matrix.trace,Fintype.sum_prod_type]
  simp only [Matrix.diag_apply,projector_apply,Complex.re_sum,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem cost_nonneg (A : Local) : 0 ≤ cost A := by unfold cost; positivity

theorem cost_le_mass (A : Local) : cost A ≤ mass A := by
  rw [cost,Matrix.det_fin_two,mass_entries]
  simp only [Fin.sum_univ_two]
  have e := norm_sub_le (A 0 0*A 1 1) (A 0 1*A 1 0)
  rw [norm_mul,norm_mul] at e
  nlinarith only [e,sq_nonneg (‖A 0 0‖-‖A 1 1‖),sq_nonneg (‖A 0 1‖-‖A 1 0‖)]

theorem projector_smul (t : ℝ) (A : Local) :
    projector (t • A) = t^2 • projector A := by
  ext i j
  simp only [projector_apply,Matrix.smul_apply,Complex.real_smul,map_mul,
    Complex.conj_ofReal,Complex.ofReal_pow]
  ring

theorem cost_smul (t : ℝ) (A : Local) : cost (t • A) = t^2 * cost A := by
  rw [cost,cost,Matrix.det_smul_of_tower,Fintype.card_fin,norm_smul,Real.norm_of_nonneg
    (sq_nonneg t)]
  ring

theorem mass_smul (t : ℝ) (A : Local) : mass (t • A) = t^2 * mass A := by
  rw [mass,projector_smul,trace_smul,Complex.smul_re]
  rfl

theorem flat_filter (F G A : Local) :
    (F ⊗ₖ G) *ᵥ flat A = flat (F*A*Gᵀ) := by
  funext ⟨i,j⟩
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,kronecker_apply,
    flat,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ring

theorem projector_filter (F G A : Local) :
    localPair F G (projector A) = projector (F*A*Gᵀ) := by
  rw [localPair,conjugate,projector,projector,mul_vecMulVec,vecMulVec_mul,flat_filter,
    ← star_mulVec,flat_filter]

theorem cost_filter {F G : Local} (hf : F.det = 1) (hg : G.det = 1) (A : Local) :
    cost (F*A*Gᵀ) = cost A := by
  rw [cost,cost,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,hf,hg,one_mul,mul_one]

end Mediation.Herald
