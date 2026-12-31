import Mediation.TripleMetric

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Solve the metric equations in the three spin directions.
Here the columns carry the unscaled solutions, before division by α. -/

variable {β : Type} [Fintype β]
open Mediation.Cell (site cubic indices pop splineError PairTest)

namespace Triple
variable (b : Triple) (q : ℝ)

def Zcol (W : Columns β) : Columns β :=
  ⟨W.l,(b.z q/b.c) • W.m,(-1:ℝ) • W.r⟩

def Xcol (k : ℝ) (W : Columns β) : Columns β :=
  ⟨(k*b.h₁ q) • W.m,
   (k*b.h₁ q) • W.l+(k*b.h₂ q) • W.r,
   (k*b.h₂ q) • W.m⟩

def Ycol (k : ℝ) (W : Columns β) : Columns β :=
  ⟨(-k*b.v₁ q) • quarter W.m,
   (k*b.v₁ q) • quarter W.l+(-k*b.v₂ q) • quarter W.r,
   (k*b.v₂ q) • quarter W.m⟩

namespace Active
variable {b : Triple} {q : ℝ} (h : b.Active q)
include h

theorem pseudo : b.c*(b.z q/b.c) = b.z q := by
  by_cases hc : b.c=0
  · have hh := h.c
    rw [hc,abs_nonpos_iff] at hh
    simp [hc,hh]
  exact mul_div_cancel₀ _ hc

theorem h_left : (b.s q+b.c)*b.h₁ q+b.d*b.h₂ q=b.x := by
  have hp := h.Δp
  unfold Triple.h₁ Triple.h₂
  field_simp
  unfold Δ Triple.det T
  ring

theorem h_right : (b.t q+b.c)*b.h₂ q+b.d*b.h₁ q=b.y := by
  have hp := h.Δp
  unfold Triple.h₁ Triple.h₂
  field_simp
  unfold Δ Triple.det T
  ring

theorem v_left : (b.s q+b.c)*b.v₁ q-b.d*b.v₂ q=b.x := by
  have hp := h.Δp
  unfold v₁ v₂
  field_simp
  unfold Δ Triple.det T
  ring

theorem v_right : (b.t q+b.c)*b.v₂ q-b.d*b.v₁ q=b.y := by
  have hp := h.Δp
  unfold v₁ v₂
  field_simp
  unfold Δ Triple.det T
  ring

theorem v_left_pos : 0 ≤ b.v₁ q := div_nonneg
  (add_nonneg (mul_nonneg (add_nonneg h.tp.le h.c_nn) h.x.le) (mul_nonneg h.d h.y.le)) h.Δp.le

theorem v_right_pos : 0 ≤ b.v₂ q := div_nonneg
  (add_nonneg (mul_nonneg (add_nonneg h.sp.le h.c_nn) h.y.le) (mul_nonneg h.d h.x.le)) h.Δp.le

theorem Z_bob (W : Columns β) {L : Sq β} (hl : L.IsHermitian) :
    b.metric q (b.Zcol q W) (W.apply L) =
      b.s q * dp W.l (L *ᵥ W.l) + b.z q * dp W.m (L *ᵥ W.m) -
      b.t q * dp W.r (L *ᵥ W.r) := by
  simp only [metric,Zcol,Columns.apply,dp_scale]
  rw [dp_bob hl W.l W.r]
  linear_combination dp W.m (L *ᵥ W.m)*h.pseudo

theorem X_bob (W : Columns β) (k : ℝ) {L : Sq β} (hl : L.IsHermitian) :
    b.metric q (b.Xcol q k W) (W.apply L) =
      k * (b.x * (form L W.m W.l).re + b.y * (form L W.r W.m).re) := by
  simp only [metric,Xcol,Columns.apply,dp_scale,dp_add]
  rw [dp_bob hl W.m W.l,dp_bob hl W.r W.m]
  unfold dp
  rw [← form,← form]
  linear_combination k*(form L W.m W.l).re*h.h_left + k*(form L W.r W.m).re*h.h_right

theorem Y_bob (W : Columns β) (k : ℝ) {L : Sq β} (hl : L.IsHermitian) :
    b.metric q (b.Ycol q k W) (W.apply L) =
      k * (b.x * (Complex.I*form L W.m W.l).re + b.y * (Complex.I*form L W.r W.m).re) := by
  simp only [metric,Ycol,Columns.apply,dp_scale,dp_add]
  rw [dp_bob_i hl W.m W.l,dp_bob_i hl W.r W.m]
  simp only [dp_quarter,Complex.I_mul_re]
  rw [← form,← form]
  linear_combination -k*(form L W.m W.l).im*h.v_left - k*(form L W.r W.m).im*h.v_right

end Active
end Triple

end Mediation.Planes
