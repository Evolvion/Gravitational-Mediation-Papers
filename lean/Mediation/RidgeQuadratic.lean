import Mediation.ThresholdOrder
import Mediation.RidgeLimit

/-! Bell score on the two conditional momentum vectors. The normalized
payoff is half the score minus one. Both coherence orientations remain
in the formula. -/

noncomputable section
namespace Mediation.Ridge
open scoped Matrix ComplexOrder ComplexConjugate Topology
open Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000

variable {ι : Type} [Fintype ι]

def ip (x y : ι → ℂ) := star x ⬝ᵥ y
def form (B : Sq ι) (x y : ι → ℂ) := ip x (B *ᵥ y)
def Sharp [DecidableEq ι] (B : Sq ι) := B.IsHermitian ∧ B * B = 1

theorem form_sum (B : Sq ι) (x y : ι → ℂ) :
    form B x y = ∑ i, ∑ j, conj (x i)*B i j*y j := by
  simp only [form,ip,dotProduct,mulVec,Pi.star_apply,Complex.star_def,Finset.mul_sum,mul_assoc]

theorem ip_unit {x : ι → ℂ} (hx : ip x x = 1) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ = 1 := by
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  have he : inner ℂ v v = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    exact hx
  have hh : ‖v‖^2 = (1:ℝ) := by
    have hu := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) v
    rw [he] at hu
    change (1:ℂ) = (‖v‖:ℂ)^2 at hu
    rw [← Complex.ofReal_pow,← Complex.ofReal_one,Complex.ofReal_inj] at hu
    exact hu.symm
  exact le_antisymm (by change ‖v‖ ≤ 1; nlinarith only [hh]) (by
    change 1 ≤ ‖v‖; nlinarith only [hh,norm_nonneg v])

theorem ip_bound {x y : ι → ℂ} (hx : ip x x = 1) (hy : ip y y = 1) : ‖ip x y‖ ≤ 1 := by
  have hh := norm_inner_le_norm (𝕜:=ℂ) (WithLp.toLp 2 x : EuclideanSpace ℂ ι)
    (WithLp.toLp 2 y : EuclideanSpace ℂ ι)
  rw [ip_unit hx,ip_unit hy,one_mul,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at hh
  exact hh

theorem form_entry (U M : Sq ι) (i j : ι) :
    form M (U.col i) (U.col j) = (Uᴴ*M*U) i j := by
  rw [form_sum,Matrix.mul_apply,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_apply,Finset.sum_mul]
  simp [Matrix.col]

theorem form_cont {A : ℝ → Sq ι} {x y : ℝ → ι → ℂ}
    (hA : ∀ i j, Continuous fun t => A t i j)
    (hx : ∀ i, Continuous fun t => x t i)
    (hy : ∀ i, Continuous fun t => y t i) :
    Continuous (fun t => form (A t) (x t) (y t)) := by
  simp only [form_sum]
  fun_prop

variable [DecidableEq ι]

theorem sharp_bound {B : Sq ι} (hb : Sharp B) {x y : ι → ℂ}
    (hx : ip x x = 1) (hy : ip y y = 1) : ‖form B x y‖ ≤ 1 := by
  apply ip_bound hx
  rw [ip,star_mulVec,hb.1.eq,← dotProduct_mulVec,mulVec_mulVec,hb.2,one_mulVec]
  exact hy

theorem sharp_rotate {B U : Sq ι} (hb : Sharp B) (hu : Uᴴ*U = 1) :
    Sharp (U*B*Uᴴ) := by
  refine ⟨?_,?_⟩
  · rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      hb.1.eq,Matrix.mul_assoc]
  · have hh : U*Uᴴ = 1 := mul_eq_one_comm.mp hu
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (U*B),hu,
      Matrix.mul_one,Matrix.mul_assoc U B B,hb.2,Matrix.mul_one,hh]

theorem sharp_neg {B : Sq ι} (hb : Sharp B) : Sharp (-B) :=
  ⟨hb.1.neg,by rw [neg_mul_neg,hb.2]⟩

theorem form_rotated (B : Sq ι) {U : Sq ι} (hu : Uᴴ*U = 1) (i j : ι) :
    form (U*B*Uᴴ) (U.col i) (U.col j) = B i j := by
  rw [form_entry,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,
    Matrix.mul_assoc,hu,Matrix.mul_one]

def bellExpr (ω t : ℝ) (x y : ι → ℂ) (B : Bool → Sq ι) :=
  form (B false) x x + form (B true) x x - form (B false) y y - form (B true) y y +
  (V:ℂ)*rot (-ω) t * (form (B false) y x - form (B true) y x) +
  (V:ℂ)*rot ω t * (form (B false) x y - form (B true) x y)

def pay (ω t : ℝ) (x y : ι → ℂ) (B : Bool → Sq ι) : ℝ :=
  (bellExpr ω t x y B).re/4-1

omit [DecidableEq ι] in
theorem pay_cont {A : ℝ → Bool → Sq ι} {x y : ℝ → ι → ℂ} {s : ℝ → ℝ} (ω : ℝ)
    (hA : ∀ b i j, Continuous fun t => A t b i j)
    (hx : ∀ i, Continuous fun t => x t i)
    (hy : ∀ i, Continuous fun t => y t i)
    (hs : Continuous s) :
    Continuous (fun t => pay ω (s t) (x t) (y t) (A t)) := by
  simp only [pay,bellExpr,form_sum,rot]
  fun_prop

theorem pay_bound {B : Bool → Sq ι} (hb : ∀ b, Sharp (B b)) {x y : ι → ℂ}
    (hx : ip x x = 1) (hy : ip y y = 1) (ω t : ℝ) : |pay ω t x y B| ≤ 12 := by
  have dia (z : ι → ℂ) (hz : ip z z = 1) (b : Bool) :=
    abs_le.mp ((Complex.abs_re_le_norm _).trans (sharp_bound (hb b) hz hz))
  have cross (s : ℝ) (z w : ι → ℂ) (hz : ip z z = 1) (hw : ip w w = 1) :
      |((V:ℂ)*rot s t * (form (B false) z w - form (B true) z w)).re| ≤ 2 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,norm_mul,rot_unit,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (rate_bounds.1.trans rate_bounds.2.1)]
    have hh := (norm_sub_le _ _).trans
      (add_le_add (sharp_bound (hb false) hz hw) (sharp_bound (hb true) hz hw))
    exact (mul_le_mul rate_bounds.2.2 hh (norm_nonneg _) zero_le_one).trans_eq (by norm_num)
  simp only [pay,bellExpr,Complex.add_re,Complex.sub_re]
  apply abs_le.mpr
  constructor <;> linarith only [dia x hx true,dia x hx false,dia y hy true,dia y hy false,
    abs_le.mp (cross (-ω) y x hy hx),abs_le.mp (cross ω x y hx hy)]

end Mediation.Ridge
