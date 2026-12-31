import Mediation.HeraldAmplitude

/-! Partial-transpose absolute value for an arbitrary pure state. Its
square factors into the two Gram matrices. In dimension two the shifted
Gram matrices give a positive square root without choosing singular
vectors. -/

noncomputable section
namespace Mediation.Herald
open Matrix Set
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

def pt (ρ : Native) : Native := Matrix.of (fun i j => ρ (i.1,j.2) (j.1,i.2))

theorem pt_trace (ρ : Native) : (pt ρ).trace = ρ.trace := rfl
theorem pt_add (ρ σ : Native) : pt (ρ+σ) = pt ρ+pt σ := rfl
theorem pt_smul (t : ℝ) (ρ : Native) : pt (t • ρ) = t • pt ρ := rfl

theorem pt_self {ρ : Native} (h : ρ.IsHermitian) : IsSelfAdjoint (pt ρ) := by
  rw [IsSelfAdjoint,Matrix.star_eq_conjTranspose]
  ext ⟨i,j⟩ ⟨k,l⟩
  exact congrArg (fun A : Native => A (i,l) (k,j)) h

theorem pt_square (A : Local) :
    pt (projector A) * pt (projector A) = (A*Aᴴ) ⊗ₖ (Aᴴ*A) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [pt,Matrix.mul_apply,Matrix.of_apply,Fintype.sum_prod_type,projector_apply,
    kronecker_apply,Matrix.conjTranspose_apply,← starRingEnd_apply,
    Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ring

def shift (A : Local) (t : ℝ) : Local := A + t • (1 : Local)

theorem shift_pos {A : Local} (h : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (shift A t).PosSemidef := h.add (PosSemidef.one.smul ht)

theorem shift_trace (A : Local) (t : ℝ) : (shift A t).trace = A.trace + 2*t := by
  rw [shift,trace_add,trace_smul,Complex.real_smul,Matrix.trace_one,Fintype.card_fin]
  push_cast
  ring

theorem shift_square (A : Local) (t : ℝ) (hd : A.det = (t:ℂ)^2) {s : ℝ}
    (ht : A.trace = (s:ℂ)) :
    shift A t * shift A t = (s+2*t) • A := by
  ext i j
  rw [Matrix.det_fin_two] at hd
  rw [Matrix.trace,Fin.sum_univ_two] at ht
  simp only [Matrix.diag_apply] at ht
  rw [Matrix.smul_apply,Complex.real_smul]
  push_cast
  rw [← ht]
  fin_cases i <;> fin_cases j <;>
    simp [shift,Matrix.mul_apply,Fin.sum_univ_two,Complex.real_smul] <;> ring_nf <;>
    linear_combination -hd

def size (A : Local) := mass A + cost A

def magnitude (A : Local) : Native :=
  (size A)⁻¹ • (shift (A*Aᴴ) ‖A.det‖ ⊗ₖ shift (Aᴴ*A) ‖A.det‖)

theorem magnitude_pos (A : Local) : (magnitude A).PosSemidef :=
  ((shift_pos (Matrix.posSemidef_self_mul_conjTranspose A) (norm_nonneg A.det)).kronecker
    (shift_pos (Matrix.posSemidef_conjTranspose_mul_self A) (norm_nonneg A.det))).smul
    (inv_nonneg.mpr (add_nonneg (mass_nonneg A) (cost_nonneg A)))

theorem magnitude_trace (A : Local) : (magnitude A).trace = (size A : ℂ) := by
  rw [magnitude,trace_smul,Matrix.trace_kronecker,shift_trace,shift_trace,
    trace_mul_comm Aᴴ,mass_gram,Complex.real_smul,size,cost]
  push_cast
  generalize (mass A:ℂ)+2*(‖A.det‖:ℂ) = t
  by_cases e : t = 0
  · rw [e,mul_zero,mul_zero]
  rw [inv_mul_cancel_left₀ e]

theorem magnitude_square (A : Local) (ha : 0 < mass A) :
    magnitude A * magnitude A = pt (projector A) * pt (projector A) := by
  have e : (A*Aᴴ).det = (‖A.det‖:ℂ)^2 := by
    rw [Matrix.det_mul,Matrix.det_conjTranspose,mul_comm,← starRingEnd_apply,Complex.conj_mul']
  have f : (Aᴴ*A).det = (‖A.det‖:ℂ)^2 := by
    rw [Matrix.det_mul,Matrix.det_conjTranspose,← starRingEnd_apply,Complex.conj_mul']
  have hs : size A ≠ 0 := (add_pos_of_pos_of_nonneg ha (cost_nonneg A)).ne'
  rw [magnitude,Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_kronecker_mul,
    shift_square _ _ e (mass_gram A),shift_square _ _ f
      ((trace_mul_comm Aᴴ A).trans (mass_gram A)),Matrix.smul_kronecker,
    Matrix.kronecker_smul,pt_square]
  change (size A)⁻¹ • (size A)⁻¹ • size A • size A • _ = _
  rw [inv_smul_smul₀ hs,inv_smul_smul₀ hs]

theorem pt_abs (A : Local) (ha : 0 < mass A) :
    CFC.abs (pt (projector A)) = magnitude A := by
  have h := pt_self (projector_pos A).isHermitian
  rw [CFC.abs,CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _) (magnitude_pos A).nonneg,
    h.star_eq,magnitude_square A ha]

end Mediation.Herald
