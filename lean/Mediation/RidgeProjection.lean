import Mediation.RidgeTags

/-! Spectral projections of the finite Fourier tag. The readout weights
sum to one exactly, even when the signal is between grid points. -/

noncomputable section
namespace Mediation.Ridge
open scoped Matrix ComplexOrder ComplexConjugate Topology
open Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000

open Real Filter Set

variable {n : ℕ}

def projector (i : Fin n) : Sq (Fin n) :=
  vecMulVec (tag n (clock i)) (star (tag n (clock i)))

def prob (i : Fin n) (x : ℝ) := ‖ip (tag n (clock i)) (tag n x)‖^2

theorem proj_adj (i : Fin n) : (projector i)ᴴ = projector i := by
  rw [projector,conjTranspose_vecMulVec,star_star]

theorem proj_mul (hn : 0 < n) (i j : Fin n) :
    projector i * projector j = if i=j then projector i else 0 := by
  unfold projector
  rw [vecMulVec_mul_vecMulVec]
  have hh := tag_grid hn i j
  unfold ip at hh
  rw [hh]
  split <;> simp_all only [one_smul,zero_smul,vecMulVec_zero]

theorem proj_sum (hn : 0 < n) : ∑ i : Fin n, projector i = 1 := by
  let U : Sq (Fin n) := Matrix.of fun i j => tag n (clock j) i
  have hh : Uᴴ*U = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact tag_grid hn i j
  have hh' : U*Uᴴ = 1 := mul_eq_one_comm.mp hh
  rw [← hh']
  ext i j
  rw [Matrix.mul_apply,Matrix.sum_apply]
  rfl

theorem proj_measure (i : Fin n) (x : ℝ) :
    form (projector i) (tag n x) (tag n x) = (prob i x:ℂ) := by
  let u := tag n (clock i)
  let v := tag n x
  have he : MulOpposite.op (star u ⬝ᵥ v) • u = (star u ⬝ᵥ v) • u := by
    funext j
    change u j * _ = _ * u j
    exact mul_comm _ _
  rw [form,ip,projector,vecMulVec_mulVec,he,dotProduct_smul,smul_eq_mul,
    star_dotProduct v u,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl

theorem prob_sum (hn : 0 < n) (x : ℝ) : ∑ i : Fin n, prob i x = 1 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,← proj_measure,form,ip,← dotProduct_sum,
    ← Matrix.sum_mulVec,proj_sum hn,one_mulVec,Complex.ofReal_one]
  exact tag_unit hn _

theorem prob_nonneg (i : Fin n) (x : ℝ) : 0 ≤ prob i x := sq_nonneg _

theorem clock_bounds (i : Fin n) : 0 ≤ clock i ∧ clock i < 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast i.pos
  exact ⟨by unfold clock; positivity,(div_lt_one hn).mpr (by exact_mod_cast i.isLt)⟩

theorem prob_far (i : Fin n) (x : ℝ) {a : ℝ} (ha : 0 < a)
    (hh : a ≤ ‖circle (x-clock i)-1‖) :
    prob i x ≤ (2/a)^2/(n:ℝ)^2 := by
  have hne := sub_ne_zero.mp (norm_pos_iff.mp (ha.trans_le hh))
  have he : ‖circle (x-clock i)^n-1‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_pow,circle_norm,one_pow,norm_one]
    norm_num
  rw [prob,tag_ip,geom_sum_eq hne, norm_div,norm_div,Complex.norm_natCast,div_pow]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (div_le_div₀ (by norm_num) he ha hh) _) (by positivity)

end Mediation.Ridge
