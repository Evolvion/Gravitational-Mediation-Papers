import Mediation.TripleSignal

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Exact energies in the three directions. Only the outer-column
correlation appears in the purely transverse terms. -/

variable {β : Type} [Fintype β]
open Mediation.Cell (site cubic indices pop splineError PairTest)

namespace Normalized
variable {W : Columns β} {g₁ g₂ : ℝ} (u : Normalized W g₁ g₂)
include u

theorem outer : |dp W.l W.r| ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs]
  exact (dp_sq _ _).trans_eq (by rw [u.l,u.r]; norm_num)

theorem lm_bound : |(ip W.l W.m).im| ≤ g₁ :=
  (Complex.abs_im_le_norm _).trans_eq u.lm

theorem mr_bound : |(ip W.m W.r).im| ≤ g₁ :=
  (Complex.abs_im_le_norm _).trans_eq u.mr

end Normalized

namespace Triple

namespace Active
variable {b : Triple} {q : ℝ} (h : b.Active q)
include h

variable {W : Columns β} {g₁ g₂ : ℝ} (u : Normalized W g₁ g₂)
include u

omit h in
theorem W_energy : b.energy q W = b.T q+2*b.d*dp W.l W.r := by
  rw [b.energy_eq,u.l,u.m,u.r,T]
  ring

theorem Z_energy : b.energy q (b.Zcol q W) = b.Tz q-2*b.d*dp W.l W.r := by
  rw [b.energy_eq]
  simp only [Zcol,cost_scale,u.l,u.m,u.r,dp_right,Tz]
  have he : b.c*(b.z q/b.c)^2 = (b.z q)^2/b.c := by
    have hh := h.pseudo
    linear_combination (b.z q/b.c)*hh
  linarith only [he]

theorem X_energy (k : ℝ) :
    b.energy q (b.Xcol q k W) =
      k^2*(b.x*b.h₁ q+b.y*b.h₂ q+2*b.c*b.h₁ q*b.h₂ q*dp W.l W.r) := by
  rw [b.energy_eq]
  simp only [Xcol,cost_scale,cost_add,dp_scale,dp_right,u.l,u.m,u.r]
  have hh : dp W.m W.m = 1 := u.m
  rw [hh]
  linear_combination (k^2*b.h₁ q)*h.h_left + (k^2*b.h₂ q)*h.h_right

theorem Y_energy (k : ℝ) :
    b.energy q (b.Ycol q k W) =
      k^2*(b.x*b.v₁ q+b.y*b.v₂ q-2*b.c*b.v₁ q*b.v₂ q*dp W.l W.r) := by
  rw [b.energy_eq]
  simp only [Ycol,cost_scale,cost_add,dp_scale,dp_right,cost_quarter,dp_quarters,u.l,u.m,u.r]
  have hh : dp W.m W.m = 1 := u.m
  rw [hh]
  linear_combination (k^2*b.v₁ q)*h.v_left + (k^2*b.v₂ q)*h.v_right

omit u in
theorem mixed (k : ℝ) :
    b.metric q (b.Zcol q W) (b.Ycol q k W) =
      k*((b.x+(b.z q-b.c)*b.v₁ q)*(ip W.l W.m).im-
      (b.y-(b.z q+b.c)*b.v₂ q)*(ip W.m W.r).im) := by
  simp only [metric,Zcol,Ycol,dp_scale,dp_right,dp_right_add]
  simp only [dp_quarter_second]
  rw [ip_swap W.l W.m,ip_swap W.m W.r,Complex.conj_im,Complex.conj_im]
  linear_combination k*(ip W.l W.m).im*h.v_left - k*(ip W.m W.r).im*h.v_right +
    (k*b.v₁ q*(ip W.l W.m).im + k*b.v₂ q*(ip W.m W.r).im)*h.pseudo

end Active
end Triple

end Mediation.Planes
