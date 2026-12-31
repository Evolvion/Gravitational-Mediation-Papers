import Mediation.HeraldFiltered

/-! The finite separable cone used by the other papers has zero
convex-roof cost. Local positive factors split into the rows of
their Gram factorizations. -/

noncomputable section
namespace Mediation.Herald
open Matrix Set
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

theorem pt_common (ρ : Native) : pt ρ = Mediation.Field.transposeB ρ := rfl

theorem Ensemble.sum_zero {ι : Type*} (ρ : ι → Native) (s : Finset ι)
    (h : ∀ i, Ensemble (ρ i) 0) : Ensemble (∑ i ∈ s, ρ i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Ensemble.zero
  | insert i s e ih =>
    rw [Finset.sum_insert e]
    simpa only [zero_add] using (h i).add ih

theorem outer_zero (a b : Fin 2 → ℂ) : Ensemble (projector (vecMulVec a b)) 0 := by
  have e : cost (vecMulVec a b) = 0 := by
    have d : (vecMulVec a b).det = 0 := by
      rw [Matrix.det_fin_two]
      simp only [vecMulVec_apply]
      ring
    simp [cost,d]
  exact e ▸ Ensemble.pure (vecMulVec a b)

theorem product_zero {X Y : Local} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    Ensemble (X ⊗ₖ Y) 0 := by
  obtain ⟨B,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.nonneg
  obtain ⟨C,hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hy.nonneg
  let A (i j : Fin 2) := vecMulVec (star (B i)) (star (C j))
  have e : X ⊗ₖ Y = ∑ i, ∑ j, projector (A i j) := by
    rw [hb,hc,Matrix.star_eq_conjTranspose,Matrix.star_eq_conjTranspose]
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [kronecker_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      projector_apply,A,vecMulVec_apply,Pi.star_apply,starRingEnd_apply,
      star_mul',star_star,Fin.sum_univ_two]
    ring
  rw [e]
  exact Ensemble.sum_zero _ _ (fun i => Ensemble.sum_zero _ _ (fun _ => outer_zero _ _))

theorem separable_zero {ρ : Native} (h : Mediation.Field.Separable ρ) : Ensemble ρ 0 := by
  obtain ⟨n,X,Y,hx,hy,e⟩ := h
  have eq : ρ = ∑ i, X i ⊗ₖ Y i := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [e,Matrix.sum_apply,kronecker_apply]
  rw [eq]
  exact Ensemble.sum_zero _ _ (fun i => product_zero (hx i) (hy i))

theorem separable_scores {ρ : Native} (h : Mediation.Field.Separable ρ) (ht : ρ.trace = 1) :
    nativeConc ρ = 0 ∧ nativeNeg ρ = 0 := by
  obtain ⟨a,b⟩ := ensemble_cost ((separable_zero h).normalize ht)
  have g : 0 ≤ nativeNeg ρ := by
    have t := correction_ensemble ((separable_zero h).normalize ht)
    refine le_csInf ⟨0,show Correction ρ (2*0) by rwa [mul_zero]⟩ ?_
    intro z hz
    exact nonneg_of_mul_nonneg_right (Correction.nonneg hz) (by norm_num)
  constructor <;> linarith only [a,b,g]

end Mediation.Herald
