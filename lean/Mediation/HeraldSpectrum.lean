import Mediation.HeraldSingular
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities

/-! A trace-one positive matrix in dimension four dominates 27 det(ρ) I.
Together with the quantitative rank barrier this yields an affine matrix
inequality, which survives mixing and closure directly. -/

noncomputable section
namespace Mediation.Herald
open Real Set Mediation.Limits Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2600000

abbrev PairMatrix := Matrix (Fin 4) (Fin 4) ℂ

theorem product_bound {x : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (i : Fin 4) : 27 * (∏ j, x j) ≤ x i := by
  let S := (Finset.univ : Finset (Fin 4)).erase i
  have card : S.card = 3 := by simp [S,Finset.card_erase_of_mem]
  have hw : (∑ _j ∈ S, (1:ℝ)) = ↑(3:ℕ) := by simp [card]
  have hs' : ∑ j ∈ S, x j ≤ 1 := by
    have e : x i + ∑ j ∈ S, x j = 1 :=
      (Finset.univ.add_sum_erase x (Finset.mem_univ i)).trans hs
    linarith only [e,hp i]
  have g := Real.geom_mean_le_arith_mean S (fun _ => 1) x (by intros; norm_num)
    (by rw [hw]; norm_num) (fun j _ => hp j)
  simp only [hw,Real.rpow_one,one_mul] at g
  have mp : 0 ≤ ∏ j ∈ S, x j := Finset.prod_nonneg (fun j _ => hp j)
  have f : (∏ j ∈ S, x j) ^ (↑(3:ℕ):ℝ)⁻¹ ≤ 1/3 := by
    norm_num only [Nat.cast_ofNat] at g ⊢
    linarith only [g,hs']
  have u := pow_le_pow_left₀ (Real.rpow_nonneg mp _) f 3
  rw [Real.rpow_inv_natCast_pow mp (by norm_num)] at u
  rw [← Finset.univ.mul_prod_erase x (Finset.mem_univ i)]
  change 27*(x i * ∏ j ∈ S, x j) ≤ x i
  linarith only [mul_le_mul_of_nonneg_left u (hp i)]

theorem det_floor {A : PairMatrix} (ha : A.PosSemidef) (ht : A.trace=1)
    {r : ℝ} (hr : r ≤ 27*A.det.re) : r • (1 : PairMatrix) ≤ A := by
  let x := ha.isHermitian.eigenvalues
  have hp (i) : 0 ≤ x i := ha.eigenvalues_nonneg i
  have hs : ∑ i, x i = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one]
    exact ha.isHermitian.trace_eq_sum_eigenvalues.symm.trans ht
  have hdet : A.det.re = ∏ i, x i := by
    have u : A.det = ((∏ i, x i : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      exact ha.isHermitian.det_eq_prod_eigenvalues
    rw [u,Complex.ofReal_re]
  rw [hdet] at hr
  have p : (Matrix.diagonal (RCLike.ofReal ∘ x : Fin 4 → ℂ) - (r:ℂ) • (1 : PairMatrix)).PosSemidef := by
    rw [smul_one_eq_diagonal,diagonal_sub,posSemidef_diagonal_iff]
    intro i
    exact sub_nonneg.mpr (RCLike.ofReal_le_ofReal.mpr (hr.trans (product_bound hp hs i)))
  let U := ha.isHermitian.eigenvectorUnitary
  have h := (Unitary.isUnit_coe (U:=U)).posSemidef_star_right_conjugate_iff.mpr p
  rw [← Unitary.conjStarAlgAut_apply (S:=ℂ),map_sub,map_smul,map_one,Complex.coe_smul] at h
  rw [Matrix.le_iff]
  change ((Unitary.conjStarAlgAut ℂ PairMatrix U) (Matrix.diagonal (RCLike.ofReal ∘ x)) -
    r • (1 : PairMatrix)).PosSemidef at h
  exact ha.isHermitian.spectral_theorem.symm ▸ h

theorem rankFactor_lower : 48/135 ≤ rankFactor := by
  have p : 0 < s4 := by linarith only [rank_four]
  have e : 0.916 ≤ s3/s4 := (le_div_iff₀ p).mpr (by linarith only [rank_three,rank_four])
  have sp : 0.298 ≤ s3 := by linarith only [rank_three]
  have u := mul_le_mul critical_bounds.1.le sp (by norm_num)
    (by linarith only [critical_bounds])
  have v := mul_le_mul (show 1.298 ≤ 1+s3 by linarith only [sp])
    (pow_le_pow_left₀ (by norm_num) e 4) (by norm_num) (by linarith only [sp])
  unfold rankFactor
  linarith only [mul_le_mul u v (by norm_num) (by linarith only [u])]

theorem branch_floor {A : PairMatrix} {c n : ℝ} (ha : A.PosSemidef) (ht : A.trace=1)
    (h : (c,n,A.det.re) ∈ closure branches) :
    ((c-s3)/5) • (1 : PairMatrix) ≤ A := by
  obtain ⟨_,_,u⟩ := closure_upper h
  apply det_floor ha ht
  rcases le_total c s3 with lo|hi
  · have hg := (Complex.nonneg_iff.mp ha.det_nonneg).1
    linarith only [lo,hg]
  · linarith only [u,mul_le_mul_of_nonneg_right rankFactor_lower (sub_nonneg.mpr hi)]

end Mediation.Herald
