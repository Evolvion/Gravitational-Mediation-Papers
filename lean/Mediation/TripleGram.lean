import Mediation.TripleSettings

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Real inner-product identities for the three columns, including
the quarter-turn setting and the Hermitian defect. -/

variable {β : Type} [Fintype β]
open Mediation.Cell (site cubic indices pop splineError PairTest)

def quarter (x : β → ℂ) := Complex.I • x

theorem dp_right (x y : β → ℂ) (c : ℝ) : dp x (c • y) = c*dp x y := by
  rw [dp_symm,dp_scale,dp_symm y x]

theorem dp_right_add (x y z : β → ℂ) : dp x (y+z) = dp x y + dp x z := by
  rw [dp_symm,dp_add,dp_symm y x,dp_symm z x]

theorem dp_right_sub (x y z : β → ℂ) : dp x (y-z) = dp x y - dp x z := by
  rw [dp_symm,dp_sub,dp_symm y x,dp_symm z x]

theorem dp_quarter (x y : β → ℂ) : dp (quarter x) y = (ip x y).im := by
  rw [quarter,dp_complex,Complex.conj_I]
  simp

theorem dp_quarter_second (x y : β → ℂ) : dp x (quarter y) = -(ip x y).im := by
  rw [dp_symm,dp_quarter,ip_swap,Complex.conj_im]

theorem dp_quarters (x y : β → ℂ) : dp (quarter x) (quarter y) = dp x y := by
  rw [dp_quarter,quarter,ip,dotProduct_smul,smul_eq_mul,Complex.I_mul_im,dp,ip]

theorem cost_quarter (x : β → ℂ) : cost (quarter x) = cost x := dp_quarters x x

theorem dp_bob {B : Sq β} (h : B.IsHermitian) (x y : β → ℂ) :
    dp y (B *ᵥ x) = dp x (B *ᵥ y) := by
  rw [dp,dp,← form,← form,form_swap h y x,Complex.conj_re]

theorem dp_bob_i {B : Sq β} (h : B.IsHermitian) (x y : β → ℂ) :
    dp (quarter y) (B *ᵥ x) = -dp (quarter x) (B *ᵥ y) := by
  rw [dp_quarter,dp_quarter,← form,← form,form_swap h y x,Complex.conj_im]

theorem norm_ip_sq (x y : β → ℂ) : ‖ip x y‖^2 ≤ cost x * cost y := by
  have hh := norm_inner_le_norm (𝕜:=ℂ) (WithLp.toLp 2 x : EuclideanSpace ℂ β)
    (WithLp.toLp 2 y : EuclideanSpace ℂ β)
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at hh
  have h := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [mul_pow,cost_lp,cost_lp] at h
  exact h

theorem dp_sq (x y : β → ℂ) : dp x y ^ 2 ≤ cost x * cost y := by
  rw [dp,← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _).trans (norm_ip_sq _ _)

theorem hermitian_error {B : Sq β} (hb : B.IsHermitian) (x y : β → ℂ)
    (a b k : ℝ) :
    ip x (k • (B *ᵥ y) - b • y) - ip (k • (B *ᵥ x) - a • x) y =
      (a-b : ℝ) * ip x y := by
  have he : ip (B *ᵥ x) y = ip x (B *ᵥ y) := by
    rw [ip,star_mulVec,hb.eq,← dotProduct_mulVec,ip]
  unfold ip at he ⊢
  rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,star_sub,sub_dotProduct,
    star_smul,star_smul,star_trivial k,star_trivial a,smul_dotProduct,smul_dotProduct,he]
  simp only [Complex.real_smul,Complex.ofReal_sub]
  ring

theorem hermitian_gap {B : Sq β} (hb : B.IsHermitian) {x y : β → ℂ}
    (hx : cost x = 1) (hy : cost y = 1) (a b k : ℝ) :
    |a-b| * ‖ip x y‖ ≤ √(cost (k • (B *ᵥ x)-a • x)) + √(cost (k • (B *ᵥ y)-b • y)) := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,← hermitian_error hb,add_comm]
  apply (norm_sub_le _ _).trans
  exact add_le_add (Real.le_sqrt_of_sq_le (by rw [← one_mul (cost _),← hx]; exact norm_ip_sq _ _))
    (Real.le_sqrt_of_sq_le (by rw [← mul_one (cost _),← hy]; exact norm_ip_sq _ _))

structure Columns (β : Type) where
  l : β → ℂ
  m : β → ℂ
  r : β → ℂ

end Mediation.Planes
