import Mediation.TripleCover

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge
/-! Pointwise projected response summed over integer centers. -/

variable {β : Type} [Fintype β]
open Mediation.Cell (site cubic indices pop splineError PairTest)

theorem Triple.bound_at {b : Triple} {q e η τ : ℝ} (hb : b = Triple.empty ∨ b.Active q)
    (he : 0 ≤ e) (hη : η < 1) (hτ : 0 ≤ τ) (hτη : τ ≤ η)
    (o : Orbit β) (M : Responses β) {x y : Axis} (f : Frame x y) (t : ℝ) :
    2*(b.x*f.reply o M (Cell.pop q) (1-Cell.pop q) (√e) (t-1)+
      b.y*f.reply o M (Cell.pop q) (1-Cell.pop q) (√e) t) ≤
    b.fixed q e η τ f.s f.c ‖o.γ‖ ‖o.second‖ +
      f.s^2*b.O q e*(o.beat f.w * rot (-(2*o.ω)) t).re := by
  rcases hb with rfl|hb
  · simp [empty,fixed,base,O,Z,D,C₁,C₂,Y,Tz,T,z,s,Triple.t,det]
  have hi := hb.fixed_bound (o.sites_norm f.unit t) M f.tilt he hη hτ hτη
  rw [hb.signal o t _ M f,o.outer_re] at hi
  exact hi

def wave (n : ℤ) (S : Finset ℤ) (K : ℤ → ℝ) (ν σ : ℝ) : ℂ :=
  ∑ j ∈ S, (K j:ℂ) * rot (-ν) (site n j σ)

theorem wave_re (n : ℤ) (S : Finset ℤ) (K : ℤ → ℝ) (ν σ d : ℝ) (w : ℂ) :
    ∑ j ∈ S, d*K j*(w * rot (-ν) (site n j σ)).re =
    d*(w * wave n S K ν σ).re := by
  rw [wave,Finset.mul_sum,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm w,Complex.re_ofReal_mul,mul_assoc]

namespace MatrixTest

def fixed (n : ℤ) (b : ℤ → Triple) (q e η s c g₁ g₂ : ℝ) :=
  base n b q e - c^2*B n b q e η + 2*|s*c| * D n b q e*g₁ -
  s^2*((η-τ n b q e η)*C₁ n b q*g₁^2+τ n b q e η*C₂ n b q*g₂^2)

theorem sum_fixed (n : ℤ) (b : ℤ → Triple) (q e η s c g₁ g₂ : ℝ) :
    ∑ j ∈ centers n, (b j).fixed q e η (τ n b q e η) s c g₁ g₂ =
      fixed n b q e η s c g₁ g₂ := by
  simp only [Triple.fixed,fixed,B,base,Z,Y,D,C₁,C₂,envelope,O,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_mul,
    ← Finset.mul_sum]

end MatrixTest

namespace MatrixTest
variable {ω H q v I e η : ℝ} {n m : ℤ} {F : ℤ → ℝ} {b : ℤ → Triple}
    (h : MatrixTest ω H n m F b q v I e η)
include h

theorem allocation : τ n b q e η ≤ η :=
  sub_le_self _ (div_nonneg (sq_nonneg _) (mul_pos h.c₁ h.gap).le)

theorem pointwise (o : Orbit β) (M : Responses β) {x y : Axis} (f : Frame x y)
    (hf : ∀ t, f.reply o M (Cell.pop q) (1-Cell.pop q) (√e) t ≤ 3/2) (σ : ℝ) :
    2*(∑ j ∈ indices m, F j*f.reply o M (Cell.pop q) (1-Cell.pop q) (√e) (site n j σ)) ≤
      3*tail n m F b + fixed n b q e η f.s f.c ‖o.γ‖ ‖o.second‖ +
      f.s^2*(o.beat f.w * wave n (centers n) (O b q e) (2*o.ω) σ).re := by
  apply (h.unpaired hf σ).trans
  rw [add_assoc,← sum_fixed,← wave_re,← Finset.sum_add_distrib]
  exact add_le_add_right (Finset.sum_le_sum (fun j _ =>
    Triple.bound_at (h.active_at j) h.live.le h.tilt.2 h.loss.le h.allocation o M f _)) _

end MatrixTest
end Mediation.Planes
