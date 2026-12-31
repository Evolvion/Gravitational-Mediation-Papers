import Mediation.TwinUpper
import Mediation.RidgeQuadratic

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Pure product tests suffice in each pair of finite registers. The
normalization is removed before summing, so zero rows need no convention. -/

variable {α β : Type}

def ray (x : α → ℂ) := vecMulVec x (star x)

variable [Fintype α] [Fintype β]

theorem ray_pos (x : α → ℂ) : (ray x).PosSemidef := posSemidef_vecMulVec_self_star x

theorem ray_trace (x : α → ℂ) : (ray x).trace = ip x x := by
  rw [ray,trace_vecMulVec,ip,dotProduct_comm]

theorem decompose (U : Sq α) [DecidableEq α] (hu : U.PosSemidef) :
    ∃ x : α → α → ℂ, U = ∑ i, ray (x i) := by
  open scoped MatrixOrder in
    obtain ⟨B,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hu.nonneg
    refine ⟨fun i j => conj (B i j),?_⟩
    ext j k
    simp [hb,Matrix.star_eq_conjTranspose,Matrix.mul_apply,Matrix.sum_apply,ray,vecMulVec]

theorem normalize {x : α → ℂ} (hx : ray x ≠ 0) :
    ∃ (c : ℝ) (y : α → ℂ), 0<c ∧ ip y y = 1 ∧ ray x = c • ray y := by
  let c := (ray x).trace.re
  have hc : 0 < c := by
    obtain ⟨hl,hi⟩ := Complex.nonneg_iff.mp (ray_pos x).trace_nonneg
    exact hl.lt_of_ne (fun he => hx ((ray_pos x).trace_eq_zero_iff.mp (Complex.ext he.symm hi.symm)))
  let y := (Real.sqrt c)⁻¹ • x
  have hy : ray x = c • ray y := by
    ext i j
    simp only [ray,vecMulVec_apply,Matrix.smul_apply,Pi.star_apply,Complex.star_def,y,Pi.smul_apply,
      Complex.real_smul,map_mul,map_inv₀,Complex.conj_ofReal,Complex.ofReal_inv]
    have hr : (Real.sqrt c:ℂ)^2 = (c:ℂ) := by exact_mod_cast Real.sq_sqrt hc.le
    rw [← hr]
    field_simp
  refine ⟨c,y,hc,?_,hy⟩
  have ht : (ray x).trace = (c:ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp
    (ray_pos x).trace_nonneg).2.symm
  rw [hy,trace_smul,ray_trace,Complex.real_smul] at ht
  exact mul_left_cancel₀ (by exact_mod_cast hc.ne' : (c:ℂ)≠0) (ht.trans (mul_one _).symm)

def Tested (X : α → ℝ) (Y : β → ℝ) (C D : ℝ) (M ρ : Pair α β) : Prop :=
  |expectation (law X Y C D ρ) M| ≤ 2*ρ.trace.re

variable {X : α → ℝ} {Y : β → ℝ} {C D : ℝ} {M ρ : Pair α β}

theorem Tested.zero : Tested X Y C D M 0 := by
  simp [Tested,law_zero,expectation]

theorem Tested.smul {c : ℝ} (hc : 0 < c) (h : Tested X Y C D M ρ) :
    Tested X Y C D M (c • ρ) := by
  have he : law X Y C D (c • ρ) = c • law X Y C D ρ := by
    ext i j
    simp [law,Complex.real_smul,mul_assoc]
  simp only [Tested,expectation,he,Matrix.smul_mul,trace_smul,Complex.real_smul,
    Complex.re_ofReal_mul,abs_mul,abs_of_pos hc] at h ⊢
  linarith only [mul_le_mul_of_nonneg_left h hc.le]

theorem Tested.sum {ι : Type} [Fintype ι] {σ : ι → Pair α β}
    (h : ∀ i, Tested X Y C D M (σ i)) : Tested X Y C D M (∑ i, σ i) := by
  rw [Tested,law_sum,expected_sum,trace_sum,Complex.re_sum,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)

theorem pure_suffices [DecidableEq α] [DecidableEq β] (hs : Separable ρ)
    (h : ∀ x y, ip x x = 1 → ip y y = 1 → Tested X Y C D M (ray x ⊗ₖ ray y)) :
    Tested X Y C D M ρ := by
  obtain ⟨n,U,W,hu,hw,hρ⟩ := hs
  have he : ρ = ∑ i, U i ⊗ₖ W i := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [Matrix.sum_apply,kronecker_apply,hρ]
  rw [he]
  apply Tested.sum
  intro i
  obtain ⟨x,hx⟩ := decompose _ (hu i)
  obtain ⟨y,hy⟩ := decompose _ (hw i)
  have he' : U i ⊗ₖ W i = ∑ j, ∑ k, ray (x j) ⊗ₖ ray (y k) := by
    ext ⟨r,s⟩ ⟨t,u⟩
    simp only [hx,hy,Matrix.sum_apply,kronecker_apply,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  rw [he']
  apply Tested.sum
  intro j
  apply Tested.sum
  intro k
  by_cases hj : ray (x j) = 0
  · rw [hj,zero_kronecker]; exact Tested.zero
  by_cases hk : ray (y k) = 0
  · rw [hk,kronecker_zero]; exact Tested.zero
  obtain ⟨a,u,ha,hu',he₁⟩ := normalize hj
  obtain ⟨b,v,hb,hv,he₂⟩ := normalize hk
  rw [he₁,he₂,smul_kronecker,kronecker_smul]
  exact Tested.smul ha (Tested.smul hb (h u v hu' hv))

end Mediation.Planes
