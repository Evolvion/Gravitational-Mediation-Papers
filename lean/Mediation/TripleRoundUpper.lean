import Mediation.TripleRound

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Upward bounds on the transverse energy and the absolute mixed
coefficient. The latter uses a directed bound on the coherence amplitude. -/
namespace TripleNat
open Mediation.Cell (pop)
variable {u : TripleNat} {Q a b E H : ℕ} {q : ℝ}

namespace Data
variable (h : Data u Q a b q)
include h

theorem Y_bound (E H : ℕ) :
    (u.realize Q a b).Y q (E/Q:ℝ) ≤ ((u.out Q a b E H).Y : ℝ)/unit Q a b := by
  have := h.scale
  have := h.alpha
  have := h.hq
  have := h.delta
  rw [Triple.Y,h.x_eq,h.y_eq,h.v₁_eq,h.v₂_eq]
  simp only [out]
  apply le_trans _ (div_le_div_of_nonneg_right (ceil_ge _ _) h.scale.le)
  simp only [realize,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply le_of_eq
  field_simp

theorem d₁_eq :
    |(u.realize Q a b).x+((u.realize Q a b).z q-(u.realize Q a b).c)*(u.realize Q a b).v₁ q| =
      (u.d₁ a b:ℝ)/(unit Q a b*u.delta a b) := by
  have := h.scale
  have := h.delta
  have hs : a*u.r ≤ u.c+b*u.l := by
    have hh := h.hc
    unfold z diff at hh
    omega
  rw [h.x_eq,h.z_eq,h.v₁_eq,d₁,diff_eq,← abs_of_pos
    (show 0 < unit Q a b * (u.delta a b:ℝ) by positivity),← abs_div]
  congr 1
  simp only [realize,Nat.cast_mul,Nat.cast_sub hs,Nat.cast_add]
  field_simp
  ring

theorem d₂_eq :
    |(u.realize Q a b).y-((u.realize Q a b).z q+(u.realize Q a b).c)*(u.realize Q a b).v₂ q| =
      (u.d₂ a b:ℝ)/(unit Q a b*u.delta a b) := by
  have := h.scale
  have := h.delta
  have hs : b*u.l ≤ u.c+a*u.r := by
    have hh := h.hc
    unfold z diff at hh
    omega
  rw [h.y_eq,h.z_eq,h.v₂_eq,d₂,diff_eq,← abs_of_pos
    (show 0 < unit Q a b * (u.delta a b:ℝ) by positivity),← abs_div]
  congr 1
  simp only [realize,Nat.cast_mul,Nat.cast_sub hs,Nat.cast_add]
  field_simp
  ring

theorem D_bound (hh : E*Q ≤ H^2) :
    (u.realize Q a b).D q (E/Q:ℝ) ≤ ((u.out Q a b E H).D : ℝ)/unit Q a b := by
  have := h.scale
  have := h.alpha
  have := h.hq
  have := h.delta
  have he : √(E/Q:ℝ) ≤ (H:ℝ)/Q := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [div_pow]
    field_simp
    exact_mod_cast hh
  rw [Triple.D,h.d₁_eq,h.d₂_eq]
  simp only [realize,out]
  apply le_trans _ (div_le_div_of_nonneg_right (ceil_ge _ _) h.scale.le)
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he
    (show 0 ≤ (u.α:ℝ)/Q by positivity)) (by positivity)).trans
  simp only [Nat.cast_add,Nat.cast_mul]
  apply le_of_eq
  field_simp


end Data
end TripleNat

end Mediation.Planes
