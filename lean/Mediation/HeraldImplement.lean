import Mediation.HeraldCovariance

/-! Exact implementation of every positive-trace auxiliary pulse by two
pairs of contraction filters and a constant bare generator. The successful
probability is positive and at most one without uniform estimates. -/

noncomputable section
namespace Mediation.Herald
open Mediation.Spin Matrix NormedSpace Set
set_option maxHeartbeats 3200000

theorem paired_product (F : Local) (x y : Quad) :
    Matrix.of (paired F (vecMulVec x y)) = vecMulVec (transfer F *ᵥ x) (transfer F *ᵥ y) := by
  change transfer F * vecMulVec x y * (transfer F)ᵀ = _
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_transpose]

theorem pulse_conj {F : Local} {x u : Axis} {r : ℝ}
    (h : localSpin x u * F = r • (F*localSpin bare 0)) (Z : Grid) (d : ℝ) :
    paired F (pulse bare 0 Z (d*r^2)) = pulse x u (paired F Z) d := by
  have g : SemiconjBy (paired F) ((d*r^2) • operator bare 0) (d • operator x u) := by
    apply ContinuousLinearMap.ext
    intro W
    rw [mul_apply_eq_comp,mul_apply_eq_comp,_root_.smul_apply,
      _root_.smul_apply,map_smul,operator_covariance h,smul_smul]
  have e : paired F * exp ((d*r^2) • operator bare 0) = exp (d • operator x u) * paired F := by
    have e1 := (exp_series_hasSum_exp' (𝕂:=ℝ) ((d*r^2) • operator bare 0)).mul_left (paired F)
    have e2 := (exp_series_hasSum_exp' (𝕂:=ℝ) (d • operator x u)).mul_right (paired F)
    apply e1.unique
    apply e2.congr_fun
    intro n
    rw [mul_smul_comm,smul_mul_assoc]
    exact congrArg (fun A : Grid →L[ℝ] Grid => (n.factorial:ℝ)⁻¹ • A)
      (show paired F * ((d*r^2) • operator bare 0)^n = (d • operator x u)^n * paired F from
        g.pow_right n)
  have k := congrArg (fun A : Grid →L[ℝ] Grid => A Z) e
  simpa only [mul_apply_eq_comp,pulse] using! k

def filteredPulse (F G : Local) (Z : Grid) (d : ℝ) :=
  paired F (pulse bare 0 (paired G Z) d)

theorem filtered_eq {F : Local} {x u : Axis} {r : ℝ} (hf : IsUnit F.det)
    (h : localSpin x u * F = r • (F*localSpin bare 0)) (Z : Grid) (d k : ℝ) :
    filteredPulse (k • F) (k • F⁻¹) Z (d*r^2) = k^8 • pulse x u Z d := by
  rw [filteredPulse,paired_smul,paired_smul]
  have p : pulse bare 0 (k^4 • paired F⁻¹ Z) (d*r^2) =
      k^4 • pulse bare 0 (paired F⁻¹ Z) (d*r^2) := map_smul _ _ _
  rw [p,map_smul,smul_smul,show k^4*k^4=k^8 by ring,pulse_conj h,← paired_mul,
    Matrix.mul_nonsing_inv F hf,paired_one]

theorem twirl_scale {k : ℝ} (h : 0 < k) {Z : Grid} (hz : 0 < Z 0 0) :
    twirl (k • Z) = twirl Z := by
  apply Prod.ext <;> simp only [twirl,Pi.smul_apply,smul_eq_mul] <;> field_simp

/-- F follows the interaction and G precedes it. Both act identically
on the two sites. The time in the conclusion uses the fixed unit-rate
generator, independent of the chosen local filters. -/
theorem implement {x u : Axis} {p : Plane} {d : ℝ} (ho : ortho x u) (hg : len u < len x)
    (hd : 0 < d) (live : 0 < traceAt x u p d) :
    ∃ (F G : Local) (δ : ℝ), valid F ∧ valid G ∧ 0 < δ ∧
      filteredPulse F G (state p) δ 0 0 ∈ Ioc (0:ℝ) 1 ∧
      twirl (filteredPulse F G (state p) δ) = turn x u p d := by
  obtain ⟨F,hF,h⟩ := local_similarity ho hg
  obtain ⟨k,hk,h1,h2,q⟩ := scale_pair F F⁻¹ live
  have hp : 0 < splitting x u := Real.sqrt_pos.mpr (sub_pos.mpr hg)
  refine ⟨k • F,k • F⁻¹,d*(splitting x u)^2,h1,h2,by positivity,?_⟩
  rw [filtered_eq hF h]
  exact ⟨q,twirl_scale (by positivity) live⟩

end Mediation.Herald
