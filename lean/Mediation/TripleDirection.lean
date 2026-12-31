import Mediation.TripleLoss

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge
/-! Pointwise projected response of a single adjacent pair. The two
penalty terms are charged before the oscillatory contribution is summed. -/

variable {β : Type} [Fintype β]
open Mediation.Cell (site cubic indices pop splineError PairTest)

namespace Triple

def fixed (b : Triple) (q e η τ s c g₁ g₂ : ℝ) :=
  b.base q e - c^2*(b.Z q-b.Y q e/(1-η)-|b.O q e|) + 2*|s*c| * b.D q e*g₁ -
  s^2*((η-τ)*b.C₁ q*g₁^2+τ*b.C₂ q*g₂^2)

theorem direction {a w x y z s c η p m r u v : ℝ} (ha : 0 < a) (he : η < 1)
    (ht : s^2+c^2=1)
    (hy : u+v+2*a*r ≤ x+(s^2*z+c^2*y+2*s*c*m)+a^2*w)
    (hu : 0 ≤ u) (hv : η*p-η/(1-η)*c^2*y ≤ v) :
    2*r ≤ a*w+(z+x)/a-c^2*(z/a-y/a/(1-η))+2*s*c*(m/a)-η*(p/a) := by
  have hp := sub_pos.mpr he
  field_simp at hv ⊢
  linear_combination (1-η)*hy + (1-η)*hu + hv + (1-η)*z*ht

namespace Active
variable {b : Triple} {q : ℝ} (h : b.Active q)
include h

theorem projected (W X Y : Columns β) (M : Responses β) {s c η : ℝ}
    (ht : s^2+c^2=1) (he : η < 1) :
    let Z := b.Zcol q W
    2*(b.metric q X (W.apply M.S)+b.metric q (Z.lin Y s c) (W.apply M.T)) ≤
      b.α*b.energy q W+(b.energy q Z+b.energy q X)/b.α-
      c^2*(b.energy q Z/b.α-b.energy q Y/b.α/(1-η)) +
      2*s*c*(b.metric q Z Y/b.α)-η*(b.energy q (b.residual q W M.T s)/b.α) := by
  dsimp only
  have hj := h.young W X ((b.Zcol q W).lin Y s c) M
  rw [b.quadratic q (b.Zcol q W) Y s c] at hj
  apply direction h.ap he ht hj (h.positive _)
  have heq : ((b.Zcol q W).lin Y s c).lin (W.apply M.T) 1 (-b.α) =
      (b.residual q W M.T s).lin Y 1 c := by
    simp only [Columns.lin,residual,one_smul,add_right_comm]
  rw [heq]
  exact h.loss he _ _ _

variable {W : Columns β} {g₁ g₂ : ℝ} (u : Normalized W g₁ g₂)
include u

theorem fixed_bound (M : Responses β) {s c e η τ : ℝ}
    (ht : s^2+c^2=1) (he : 0 ≤ e) (hη : η < 1) (hτ : 0 ≤ τ) (hτη : τ ≤ η) :
    2*(b.metric q (b.Xcol q (√e) W) (W.apply M.S) +
      b.metric q ((b.Zcol q W).lin (b.Ycol q (√e) W) s c) (W.apply M.T)) ≤
    b.fixed q e η τ s c g₁ g₂ + s^2*b.O q e*dp W.l W.r := by
  apply (h.projected W _ _ M ht hη).trans
  rw [h.main_term u he,fixed]
  have ho : b.O q e*dp W.l W.r ≤ |b.O q e| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) u.outer
  have hy := div_le_div_of_nonneg_right (h.upperY u he) (sub_nonneg.mpr hη.le)
  linear_combination c^2*h.lowerZ u + c^2*hy + c^2*ho + h.upper_cross u e s c
    + h.penalty u M.ht s hτ hτη - (b.O q e*dp W.l W.r)*ht

end Active
end Triple

end Mediation.Planes
