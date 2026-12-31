import Mediation.HeraldCorrection

/-! Spectral evaluation of the least positive partial-transpose
correction. This identifies the variational definition exactly with
the sum of negative parts, including at a zero eigenvalue. -/

noncomputable section
namespace Mediation.Herald
open Matrix Set
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

def ordered (ρ : Native) := Matrix.reindex ordering ordering ρ

theorem ordered_trace (ρ : Native) : (ordered ρ).trace = ρ.trace :=
  ordering.symm.sum_comp (fun i => ρ i i)

theorem ordered_pos (ρ : Native) : (ordered ρ).PosSemidef ↔ ρ.PosSemidef := by
  refine ⟨fun h => ?_,fun h => h.submatrix _⟩
  have t := h.submatrix ordering
  simpa [ordered,Matrix.reindex_apply,Matrix.submatrix_submatrix] using t

theorem correction_ordered {ρ n} : Correction ρ (2*n) ↔
    ∃ B : PairMatrix, B.PosSemidef ∧ (ordered (pt ρ)+B).PosSemidef ∧ B.trace.re = n := by
  constructor
  · rintro ⟨B,hb,hp,e⟩
    exact ⟨ordered B,(ordered_pos _).mpr hb,(ordered_pos _).mpr hp,
      by rw [ordered_trace]; linarith only [e]⟩
  rintro ⟨B,hb,hp,e⟩
  obtain ⟨C,rfl⟩ := (Matrix.reindex ordering ordering (α:=ℂ)).surjective B
  exact ⟨C,(ordered_pos _).mp hb,(ordered_pos _).mp hp,
    by change (ordered C).trace.re = n at e; rw [ordered_trace] at e; rw [e]⟩

theorem native_neg_diag {ρ : Native} {U : PairMatrix} {w : Fin 4 → ℝ}
    (hu : Uᴴ*U = 1) (diag : Uᴴ * ordered (pt ρ) * U =
      Matrix.diagonal (fun i => (w i:ℂ))) :
    nativeNeg ρ = ∑ i, max 0 (-w i) := by
  have hv : U*Uᴴ = 1 := mul_eq_one_comm.mp hu
  let d (i : Fin 4) := max 0 (-w i)
  let D : PairMatrix := Matrix.diagonal (fun i => (d i:ℂ))
  have p : D.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr (fun i =>
    Complex.nonneg_iff.mpr ⟨le_max_left _ _,rfl⟩)
  have f : (Uᴴ * ordered (pt ρ) * U + D).PosSemidef := by
    rw [diag]
    unfold D
    rw [Matrix.diagonal_add,posSemidef_diagonal_iff]
    intro i
    simp only [Complex.nonneg_iff,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_add]
    exact ⟨by linarith only [show -w i ≤ d i from le_max_right _ _],trivial⟩
  have g : Correction ρ (2 * ∑ i, d i) := by
    apply correction_ordered.mpr
    refine ⟨U*D*Uᴴ,p.mul_mul_conjTranspose_same _,?_,?_⟩
    · have h := f.mul_mul_conjTranspose_same U
      rw [mul_add,add_mul,← mul_assoc,← mul_assoc,hv,one_mul,mul_assoc _ U Uᴴ,hv,mul_one] at h
      exact h
    rw [trace_mul_cycle,hu,one_mul,Matrix.trace_diagonal,
      Complex.re_sum]
    simp
  refine le_antisymm (by linarith only [g.neg_le]) (le_csInf ⟨_,g⟩ ?_)
  intro n hn
  obtain ⟨B,hb,hp,rfl⟩ := correction_ordered.mp hn
  have tr : (Uᴴ*B*U).trace = B.trace := by rw [trace_mul_cycle,hv,one_mul]
  have e := hp.conjTranspose_mul_mul_same U
  rw [mul_add,add_mul,diag] at e
  rw [← tr,Matrix.trace,Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  have l := (Complex.nonneg_iff.mp (e.diag_nonneg (i:=i))).1
  rw [Matrix.add_apply,Matrix.diagonal_apply_eq,Complex.add_re,Complex.ofReal_re] at l
  exact max_le (Complex.nonneg_iff.mp
    ((hb.conjTranspose_mul_mul_same U).diag_nonneg (i:=i))).1
    (by rw [Matrix.diag_apply]; linarith only [l])

theorem native_neg_spectrum {ρ : Native} (h : (ordered (pt ρ)).IsHermitian) :
    nativeNeg ρ = ∑ i, max 0 (-(h.eigenvalues i)) := by
  let U := h.eigenvectorUnitary
  have e : (U.val)ᴴ * U.val = 1 := U.property.1
  apply native_neg_diag e
  have t := h.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] at t
  change _ = U.val * _ * (U.val)ᴴ at t
  conv_lhs => rw [t]
  rw [← mul_assoc,← mul_assoc,e,one_mul,mul_assoc,e,mul_one]
  rfl

end Mediation.Herald
