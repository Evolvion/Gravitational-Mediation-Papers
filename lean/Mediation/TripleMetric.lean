import Mediation.TripleSites

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Three-column metric and its contraction inequality. The
contraction is proved on a completed square and two residual columns. -/

variable {β : Type} [Fintype β]
open Mediation.Cell (site cubic indices pop splineError PairTest)

def Columns.lin (X Y : Columns β) (a b : ℝ) : Columns β :=
  ⟨a • X.l+b • Y.l,a • X.m+b • Y.m,a • X.r+b • Y.r⟩

def Columns.apply (X : Columns β) (M : Sq β) : Columns β :=
  ⟨M *ᵥ X.l,M *ᵥ X.m,M *ᵥ X.r⟩

namespace Triple

def metric (b : Triple) (q : ℝ) (X Y : Columns β) :=
  b.s q * dp X.l Y.l + b.c * dp X.m Y.m + b.t q * dp X.r Y.r +
  b.d*(dp X.l Y.r+dp X.r Y.l)

def energy (b : Triple) (q : ℝ) (X : Columns β) := b.metric q X X

variable (b : Triple) (q : ℝ)

theorem symm (X Y : Columns β) : b.metric q Y X = b.metric q X Y := by
  rw [metric,metric,dp_symm X.l Y.l,dp_symm X.m Y.m,dp_symm X.r Y.r,dp_symm X.r Y.l,
    dp_symm X.l Y.r,add_comm (dp X.r Y.l)]

theorem bilinear (X Y Z : Columns β) (r s : ℝ) :
    b.metric q (X.lin Y r s) Z = r*b.metric q X Z+s*b.metric q Y Z := by
  simp only [metric,Columns.lin,dp_add,dp_scale]
  ring

theorem quadratic (X Y : Columns β) (r s : ℝ) :
    b.energy q (X.lin Y r s) =
      r^2*b.energy q X+s^2*b.energy q Y+2*r*s*b.metric q X Y := by
  rw [energy,b.bilinear,b.symm _ _ X,b.symm _ _ Y,b.bilinear,b.bilinear,b.symm _ X Y,
    energy,energy]
  ring

theorem energy_eq (X : Columns β) : b.energy q X =
    b.s q*cost X.l+b.c*cost X.m+b.t q*cost X.r+2*b.d*dp X.l X.r := by
  rw [energy,metric,dp_symm X.l X.r,cost,cost,cost]
  ring

theorem left_complete (X : Columns β) :
    b.s q*b.energy q X = cost (b.s q • X.l+b.d • X.r)+
      b.det q*cost X.r + b.s q*b.c*cost X.m := by
  rw [b.energy_eq,cost_add,cost_scale,cost_scale,dp_scale,dp_right,det]
  ring

theorem right_complete (X : Columns β) :
    b.t q*b.energy q X = cost (b.t q • X.r+b.d • X.l)+
      b.det q*cost X.l + b.t q*b.c*cost X.m := by
  rw [b.energy_eq,cost_add,cost_scale,cost_scale,dp_scale,dp_right,dp_symm X.l X.r,det]
  ring

namespace Active
variable {b : Triple} {q : ℝ} (h : b.Active q)
include h

theorem c_nn : 0 ≤ b.c := (abs_nonneg _).trans h.c
theorem ap : 0 < b.α := zero_lt_one.trans_le h.α
theorem tp : 0 < b.t q := mul_pos (Cell.complement_pos _) h.y
theorem sp : 0 < b.s q := by
  have hh := h.det
  unfold Triple.det at hh
  exact pos_of_mul_pos_left (by nlinarith only [hh,sq_nonneg b.d] : 0 < b.s q*b.t q) h.tp.le
theorem Δp : 0 < b.Δ q := add_pos_of_pos_of_nonneg h.det
  (mul_nonneg h.c_nn (add_nonneg (add_nonneg h.sp.le h.tp.le) h.c_nn))

theorem positive (X : Columns β) : 0 ≤ b.energy q X := by
  apply nonneg_of_mul_nonneg_right _ h.sp
  rw [b.left_complete]
  exact add_nonneg (add_nonneg (cost_nonneg _) (mul_nonneg h.det.le (cost_nonneg _)))
    (mul_nonneg (mul_nonneg h.sp.le h.c_nn) (cost_nonneg _))

theorem contraction (W : Columns β) (M : Responses β) :
    b.energy q (W.apply M.S)+b.energy q (W.apply M.T) ≤ b.energy q W := by
  apply (mul_le_mul_iff_right₀ h.sp).mp
  rw [mul_add,b.left_complete,b.left_complete,b.left_complete]
  simp only [Columns.apply,← Matrix.mulVec_smul,← Matrix.mulVec_add]
  linarith only [M.bound (b.s q • W.l+b.d • W.r),
    mul_le_mul_of_nonneg_left (M.bound W.r) h.det.le,
    mul_le_mul_of_nonneg_left (M.bound W.m) (mul_nonneg h.sp.le h.c_nn)]

theorem young (W X Y : Columns β) (M : Responses β) :
    b.energy q (X.lin (W.apply M.S) 1 (-b.α)) +
      b.energy q (Y.lin (W.apply M.T) 1 (-b.α)) +
      2*b.α*(b.metric q X (W.apply M.S)+b.metric q Y (W.apply M.T)) ≤
      b.energy q X+b.energy q Y+b.α^2*b.energy q W := by
  rw [b.quadratic,b.quadratic]
  linear_combination b.α^2*h.contraction W M

theorem loss {η : ℝ} (he : η < 1) (X Y : Columns β) (r : ℝ) :
    η*b.energy q X-η/(1-η)*r^2*b.energy q Y ≤ b.energy q (X.lin Y 1 r) := by
  have hh := h.positive (X.lin Y (1-η) r)
  rw [b.quadratic] at hh
  rw [b.quadratic]
  have hp := sub_pos.mpr he
  field_simp
  linarith only [hh]

end Active
end Triple

end Mediation.Planes
