import Mediation.Schur
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Paper I. Arbitrary finite Hermitian coefficient matrices. For a list of
diagonal modes, the centered exponential is positive at all times precisely
when the coefficient form is positive on the span of branch changes. -/

noncomputable section
namespace Mediation.Kernel
open scoped Matrix ComplexOrder ComplexConjugate Topology
open Matrix Filter Finset
set_option maxHeartbeats 3200000
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def quad (G : Matrix ι ι ℂ) (u : ι → ℂ) := (star u ⬝ᵥ G *ᵥ u).re

theorem quad_sum (G : Matrix ι ι ℂ) (u : ι → ℂ) :
    quad G u = (∑ i, ∑ j, conj (u i) * G i j * u j).re := by
  simp only [quad,mulVec,dotProduct,Pi.star_apply,Complex.star_def,mul_sum,mul_assoc]

theorem quad_nonneg {G : Matrix ι ι ℂ} (h : G.PosSemidef) (u : ι → ℂ) : 0 ≤ quad G u :=
  (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg u)).1

theorem criterion {G : Matrix ι ι ℂ} (hh : G.IsHermitian) :
    G.PosSemidef ↔ ∀ u, 0 ≤ quad G u := by
  refine ⟨fun h => quad_nonneg h, fun h => posSemidef_iff_dotProduct_mulVec.mpr ⟨hh,?_⟩⟩
  intro u
  refine Complex.nonneg_iff.mpr ⟨h u,?_⟩
  exact (Complex.conj_eq_iff_im.mp (hh.star_dotProduct_mulVec_comm u u)).symm

theorem pullback (G : Matrix κ κ ℂ) (V : Matrix κ ι ℂ) (u : ι → ℂ) :
    quad (Vᴴ * G * V) u = quad G (V *ᵥ u) := by
  rw [quad,quad,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_conjTranspose,star_star]

theorem tangent (G : Matrix ι ι ℂ) (u : ι → ℂ) (hu : ∑ i, u i = 0) :
    HasDerivAt (fun x => quad (gaussian G x) u) (quad G u) (0:ℝ) := by
  have hc : ∑ i, conj (u i) = 0 := by rw [← map_sum,hu,map_zero]
  have hdiag : (∑ i, ∑ j, conj (u i) * centered G i j * u j) =
      ∑ i, ∑ j, conj (u i) * G i j * u j := by
    have eq (i j : ι) : conj (u i) * centered G i j * u j =
        conj (u i)*G i j*u j -
        (conj (u i)*G i i/2)*u j - conj (u i)*(G j j*u j/2) := by unfold centered; ring
    simp only [eq,sum_sub_distrib,← mul_sum,← sum_mul,hu,hc,mul_zero,zero_mul,
      sub_zero]
  have hd (i j : ι) : HasDerivAt
      (fun z : ℂ => conj (u i) * Complex.exp (z * centered G i j) * u j)
      (conj (u i) * centered G i j * u j) (↑(0:ℝ)) := by
    simpa using ((((hasDerivAt_id' (↑(0:ℝ) : ℂ)).mul_const (centered G i j)).cexp.const_mul
      (conj (u i))).mul_const (u j))
  simp_rw [quad_sum]
  rw [← hdiag]
  exact (HasDerivAt.fun_sum (fun i _ =>
    HasDerivAt.fun_sum (fun j _ => hd i j))).real_of_complex

theorem early_negative {G : Matrix ι ι ℂ} {u : ι → ℂ} (hu : ∑ i, u i = 0)
    (h : quad G u < 0) : ∀ᶠ t in 𝓝[>] (0:ℝ), quad (gaussian G t) u < 0 := by
  have h0 : quad (gaussian G 0) u = 0 := by
    rw [quad_sum]
    simp [gaussian,← mul_sum,hu]
  have hd := (tangent G u hu).tendsto_slope_zero_right.eventually (gt_mem_nhds h)
  filter_upwards [hd,self_mem_nhdsWithin] with t ht ht0
  have hpos : 0 < t := ht0
  rw [zero_add,h0,sub_zero,smul_eq_mul] at ht
  exact neg_of_mul_neg_right ht (inv_nonneg.mpr hpos.le)

/-- The columns of V are branch coordinates. The differences span all
retained modes exactly when zero-sum combinations cover the target space. -/
def spans (V : Matrix κ ι ℂ) := ∀ y, ∃ u, ∑ i, u i = 0 ∧ V *ᵥ u = y

theorem onset {G : Matrix κ κ ℂ} (hh : G.IsHermitian) (bad : ¬ G.PosSemidef)
    {V : Matrix κ ι ℂ} (hv : spans V) :
    ∃ u, ∑ i, u i = 0 ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), quad (gaussian (Vᴴ * G * V) t) u < 0 := by
  rw [criterion hh] at bad
  push Not at bad
  obtain ⟨y,hy⟩ := bad
  obtain ⟨u,hu,he⟩ := hv y
  exact ⟨u,hu,early_negative hu (by rw [pullback,he]; exact hy)⟩

theorem all_times {G : Matrix κ κ ℂ} (hh : G.IsHermitian)
    {V : Matrix κ ι ℂ} (hv : spans V) :
    G.PosSemidef ↔ ∀ t : ℝ, 0 ≤ t → (gaussian (Vᴴ * G * V) t).PosSemidef := by
  refine ⟨fun h _ ht => gaussian_positive (h.conjTranspose_mul_mul_same _) ht,?_⟩
  intro ht
  by_contra bad
  obtain ⟨u,_,hu⟩ := onset hh bad hv
  obtain ⟨t,hneg,hpos⟩ := (hu.and self_mem_nhdsWithin).exists
  exact hneg.not_ge (quad_nonneg (ht t (le_of_lt hpos)) _)

end Mediation.Kernel
