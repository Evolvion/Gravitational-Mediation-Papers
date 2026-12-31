import Mediation.Witness
import Mathlib.Analysis.InnerProductSpace.Positive

/-! Paper III, Theorem 1. The input state on the remote probe and the
field is a positive linear functional on matrices over the field algebra.
This formulation includes mixed and unnormalized states. It requires
neither a finite field basis nor a pure-state purification. -/

noncomputable section
namespace Mediation.Field
open scoped Matrix ComplexOrder ComplexConjugate InnerProductSpace
open Matrix
set_option maxHeartbeats 1300000
variable {α β κ A : Type*}

theorem complex_quadratic [Fintype κ] {M : Sq κ}
    (h : ∀ x : κ → ℂ, 0 ≤ star x ⬝ᵥ M *ᵥ x) : M.PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ h
  rw [← Matrix.isSymmetric_toEuclideanLin_iff,LinearMap.isSymmetric_iff_inner_map_self_real]
  intro x
  rw [← inner_conj_symm,starRingEnd_self_apply,
    EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  have hi := (Complex.nonneg_iff.mp (h x.ofLp)).2
  change star x.ofLp ⬝ᵥ M *ᵥ x.ofLp = conj (star x.ofLp ⬝ᵥ M *ᵥ x.ofLp)
  apply Complex.ext <;> simp [← hi]

variable [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable [Fintype β] [DecidableEq β]

/-- Positivity on squares of joint observables. -/
def JointPositive (φ : Matrix β β A →ₗ[ℂ] ℂ) : Prop :=
  ∀ Z, 0 ≤ φ (star Z * Z)

/-- A finite family of field amplitudes gives a matrix of joint moments. -/
def moment (φ : Matrix β β A →ₗ[ℂ] ℂ) (T : κ → A) : Pair β κ :=
  Matrix.of fun p q => φ (Matrix.single q.1 p.1 (star (T q.2) * T p.2))

theorem moment_positive [Fintype κ] {φ : Matrix β β A →ₗ[ℂ] ℂ}
    (hφ : JointPositive φ) (T : κ → A) : (moment φ T).PosSemidef := by
  apply complex_quadratic
  intro x
  cases isEmpty_or_nonempty β with
  | inl he =>
    simp [dotProduct]
  | inr hb =>
    obtain ⟨b⟩ := hb
    let Z := ∑ p : β × κ, star (x p) • Matrix.single b p.1 (T p.2)
    have he : φ (star Z * Z) = star x ⬝ᵥ moment φ T *ᵥ x := by
      unfold Z
      rw [star_sum,Finset.mul_sum,map_sum]
      simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_mul,map_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [star_smul,star_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_single,
        smul_mul_assoc,mul_smul_comm,Matrix.single_mul_single_same,map_smul,map_smul,
        smul_eq_mul,smul_eq_mul,Pi.star_apply,moment,Matrix.of_apply]
      ring
    exact (hφ Z).trans_eq he

/-- Probe output in the Heisenberg picture. The elementary remote
observable |d⟩⟨b| multiplies the field overlap U_c† U_a. -/
def observed (φ : Matrix β β A →ₗ[ℂ] ℂ) (U : α → A) (ω : Sq α) : Pair α β :=
  Matrix.of fun p q => ω p.1 q.1 * φ (Matrix.single q.2 p.2 (star (U q.1) * U p.1))

omit [StarModule ℂ A] [Fintype β] in
theorem common_left (φ : Matrix β β A →ₗ[ℂ] ℂ) (U : α → A) {W : A}
    (hW : W * star W = 1) (ω : Sq α) :
    observed φ (fun i => star W * U i) ω = observed φ U ω := by
  ext i j
  simp only [observed,Matrix.of_apply,star_mul,star_star,mul_assoc]
  rw [← mul_assoc W,hW,one_mul]

end Mediation.Field
