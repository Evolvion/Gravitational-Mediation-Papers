import Mediation.PlaneAxes
import Mediation.CellScore

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Real Gram estimates on the conditional Bob vectors. The
contraction bound uses the binary defect, so the Bob settings
need not be projective. -/

variable {β : Type} [Fintype β]

def dp (x y : β → ℂ) := (ip x y).re
def cost (x : β → ℂ) := dp x x

theorem ip_swap (x y : β → ℂ) : ip y x = conj (ip x y) :=
  Matrix.star_dotProduct y x

theorem dp_symm (x y : β → ℂ) : dp y x = dp x y := by
  rw [dp,dp,ip_swap,Complex.conj_re]

theorem dp_add (x y z : β → ℂ) : dp (x+y) z = dp x z + dp y z := by
  rw [dp,dp,dp,ip,ip,ip,star_add,add_dotProduct,Complex.add_re]

theorem dp_sub (x y z : β → ℂ) : dp (x-y) z = dp x z - dp y z := by
  rw [dp,dp,dp,ip,ip,ip,star_sub,sub_dotProduct,Complex.sub_re]

theorem dp_scale (r : ℝ) (x y : β → ℂ) : dp (r • x) y = r * dp x y := by
  rw [dp,dp,ip,ip,star_smul,star_trivial,smul_dotProduct,Complex.real_smul,Complex.re_ofReal_mul]

theorem dp_complex (c : ℂ) (x y : β → ℂ) : dp (c • x) y = (conj c * ip x y).re := by
  rw [dp,ip,ip,star_smul,smul_dotProduct,Complex.star_def,smul_eq_mul]

theorem cost_add (x y : β → ℂ) : cost (x+y) = cost x + cost y + 2*dp x y := by
  rw [cost,dp_add,dp_symm _ x,dp_symm _ y,dp_add,dp_add,dp_symm x y,cost,cost]
  ring

theorem cost_sub (x y : β → ℂ) : cost (x-y) = cost x + cost y - 2*dp x y := by
  rw [cost,dp_sub,dp_symm _ x,dp_symm _ y,dp_sub,dp_sub,dp_symm x y,cost,cost]
  ring

theorem cost_scale (r : ℝ) (x : β → ℂ) : cost (r • x) = r^2 * cost x := by
  rw [cost,dp_scale,dp_symm _ x,dp_scale,cost]
  ring

theorem cost_complex (c : ℂ) (x : β → ℂ) : cost (c • x) = ‖c‖^2 * cost x := by
  rw [cost,dp_complex,cost,dp,ip,ip,dotProduct_smul,smul_eq_mul,← mul_assoc,
    ← Complex.normSq_eq_conj_mul_self,Complex.re_ofReal_mul,Complex.sq_norm]

theorem cost_nonneg (x : β → ℂ) : 0 ≤ cost x := by
  have hh := Complex.nonneg_iff.mp ((ray_pos x).trace_nonneg)
  rw [ray_trace] at hh
  exact hh.1

theorem contract [DecidableEq β] {B : Sq β} (hb : Binary B) (x : β → ℂ) :
    cost (B *ᵥ x) ≤ cost x := by
  have hh := (Complex.nonneg_iff.mp ((defect hb).dotProduct_mulVec_nonneg x)).1
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,Complex.sub_re] at hh
  unfold cost dp ip
  rw [star_mulVec,(hermitian hb).eq,← dotProduct_mulVec,mulVec_mulVec]
  exact sub_nonneg.mp hh

theorem form_swap {B : Sq β} (hb : B.IsHermitian) (x y : β → ℂ) :
    form B x y = conj (form B y x) := by
  rw [form,form,← ip_swap,ip,ip,star_mulVec,hb.eq,← dotProduct_mulVec]

theorem cost_lp (x : β → ℂ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ β)‖^2 = cost x := by
  let v : EuclideanSpace ℂ β := WithLp.toLp 2 x
  have hh := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) v
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at hh
  change ip x x = (‖v‖:ℂ)^2 at hh
  rw [← Complex.ofReal_pow] at hh
  exact (congrArg Complex.re hh).symm

theorem binary_bound [DecidableEq β] {B : Sq β} (hb : Binary B) {x y : β → ℂ}
    (hx : ip x x = 1) (hy : ip y y = 1) : ‖form B x y‖ ≤ 1 := by
  have hh := norm_inner_le_norm (𝕜:=ℂ) (WithLp.toLp 2 x : EuclideanSpace ℂ β)
    (WithLp.toLp 2 (B *ᵥ y) : EuclideanSpace ℂ β)
  rw [ip_unit hx,one_mul,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at hh
  apply hh.trans
  apply le_of_sq_le_sq _ zero_le_one
  rw [cost_lp,one_pow]
  exact (contract hb y).trans_eq (by rw [cost,dp,hy,Complex.one_re])

theorem scaled_step {x y : β → ℂ} {g : ℝ} (hg : 0 < g) (hy : cost y ≤ 1) (s : ℝ) :
    2*s*dp x y ≤ cost x/g + s^2*g := by
  have hh := cost_nonneg (x-(s*g) • y)
  rw [cost_sub,cost_scale,dp_symm _ x,dp_scale,dp_symm x y] at hh
  rw [← sub_le_iff_le_add,le_div_iff₀ hg]
  linarith only [hh,mul_le_mul_of_nonneg_left hy (sq_nonneg (s*g))]

end Mediation.Planes
