import Mediation.TripleEstimates

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Defects from Hermiticity constrain two adjacent columns and
the two outer columns. These are simultaneous inequalities on the
same residual, which may be apportioned between both bounds. -/

variable {β : Type} [Fintype β]
open Mediation.Cell (site cubic indices pop splineError PairTest)

def size (x : β → ℂ) := √(cost x)
theorem size_sq (x : β → ℂ) : size x^2 = cost x := Real.sq_sqrt (cost_nonneg _)
theorem size_pos (x : β → ℂ) : 0 ≤ size x := Real.sqrt_nonneg _

theorem size_dp (x y : β → ℂ) : -size x*size y ≤ dp x y := by
  rw [neg_mul,neg_le]
  apply le_of_sq_le_sq _ (mul_nonneg (size_pos _) (size_pos _))
  rw [neg_sq,mul_pow,size_sq,size_sq]
  exact dp_sq _ _

theorem gap_sq {B : Sq β} (hb : B.IsHermitian) {x y : β → ℂ}
    (hx : cost x=1) (hy : cost y=1) (a b k : ℝ) :
    (a-b)^2 * ‖ip x y‖^2 ≤
      (size (a • x + (-k) • (B *ᵥ x))+size (b • y + (-k) • (B *ᵥ y)))^2 := by
  have hh := hermitian_gap hb hx hy (-a) (-b) (-k)
  rw [neg_sub_neg,abs_sub_comm,neg_smul a,sub_neg_eq_add,neg_smul b,sub_neg_eq_add,
    add_comm _ (a • x),add_comm _ (b • y)] at hh
  have he := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow,sq_abs] at he
  exact he

theorem adjacent_penalty {U V α s c d r z g N : ℝ}
    (ha : 0<α) (hs : 0<s) (hc : 0<c) (hd : 0<d)
    (h₁ : d*U^2+s*c*V^2 ≤ s*N)
    (h₂ : (r*(c+z)/c)^2*g^2 ≤ (U+V)^2) :
    r^2*((c+z)^2*d/(c*α*(d+c*s)))*g^2 ≤ N/α := by
  have he : c*d*(U+V)^2 ≤ N*(d+c*s) := by
    apply (mul_le_mul_iff_right₀ hs).mp
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ d+c*s by positivity),
      sq_nonneg (d*U-s*c*V)]
  have hh := (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hc.le hd.le)).trans he
  field_simp at hh ⊢
  linarith only [hh]

theorem outside_penalty {U V α s t d r g N : ℝ}
    (ha : 0<α) (hs : 0<s) (ht : 0<t) (hd : 0≤d) (hp : 0<s*t-d^2)
    (h₁ : s*U^2+t*V^2-2*d*U*V ≤ N)
    (h₂ : (r- -r)^2*g^2 ≤ (U+V)^2) :
    r^2*(4*(s*t-d^2)/(α*(s+t+2*d)))*g^2 ≤ N/α := by
  have he : (s*t-d^2)*(U+V)^2 ≤ N*(s+t+2*d) := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ s+t+2*d by positivity),
      sq_nonneg ((s+d)*U-(t+d)*V)]
  have hh := (mul_le_mul_of_nonneg_left h₂ hp.le).trans he
  field_simp
  linarith only [hh]

namespace Triple
variable (b : Triple) (q : ℝ)

def residual (W : Columns β) (B : Sq β) (s : ℝ) :=
  (b.Zcol q W).lin (W.apply B) s (-b.α)

theorem residual_l (W : Columns β) (B : Sq β) (s : ℝ) :
    (b.residual q W B s).l = s • W.l+(-b.α) • (B *ᵥ W.l) := rfl
theorem residual_m (W : Columns β) (B : Sq β) (s : ℝ) :
    (b.residual q W B s).m = (s*(b.z q/b.c)) • W.m+(-b.α) • (B *ᵥ W.m) := by
  simp only [residual,Zcol,Columns.apply,Columns.lin,smul_smul]
theorem residual_r (W : Columns β) (B : Sq β) (s : ℝ) :
    (b.residual q W B s).r = (-s) • W.r+(-b.α) • (B *ᵥ W.r) := by
  simp only [residual,Zcol,Columns.apply,Columns.lin,smul_smul,mul_neg_one]

end Triple

end Mediation.Planes
