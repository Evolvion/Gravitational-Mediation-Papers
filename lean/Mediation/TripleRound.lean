import Mediation.TripleScale

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Bounds involving the quotient in the longitudinal diagonal.
The center may have zero cost. -/
namespace TripleNat
open Mediation.Cell (pop)
variable {u : TripleNat} {Q a b E H : ℕ} {q : ℝ}

namespace Data
variable (h : Data u Q a b q)
include h

theorem Tz_eq : (u.realize Q a b).Tz q =
    ((u.s a:ℝ)+u.t b+(u.z a b:ℝ)^2/u.c)/unit Q a b := by
  have := h.scale
  rw [Triple.Tz,h.s_eq,h.t_eq,← sq_abs,h.abs_z]
  simp only [realize]
  by_cases hc : u.c = 0
  · rw [hc,Nat.cast_zero,zero_div,div_zero,div_zero]
    ring
  field_simp

theorem Tz_estimate : (u.Tz a b:ℝ)/unit Q a b ≤ (u.realize Q a b).Tz q ∧
    (u.realize Q a b).Tz q ≤ ((u.Tz a b:ℝ)+1)/unit Q a b := by
  rw [h.Tz_eq,Tz,Nat.cast_add,Nat.cast_add]
  constructor
  · apply div_le_div_of_nonneg_right _ h.scale.le
    rw [← Nat.cast_pow]
    exact add_le_add_right Nat.cast_div_le _
  · apply div_le_div_of_nonneg_right _ h.scale.le
    rw [add_assoc _ _ 1,← Nat.cast_pow]
    exact add_le_add_right (floor_cost _ _) _

theorem Tz_nonneg : 2*u.d ≤ u.Tz a b := by
  have hh := h.hd
  unfold det at hh
  have he : u.d^2 < u.s a*u.t b := by omega
  have hs : 2*u.d ≤ u.s a+u.t b := by
    have hh' : (u.d:ℝ)^2 < (u.s a:ℝ)*u.t b := by exact_mod_cast he
    have hp : (0:ℝ) ≤ (u.s a:ℝ)+u.t b := by positivity
    have hh'' : 2*(u.d:ℝ) ≤ (u.s a:ℝ)+u.t b := by
      apply le_of_sq_le_sq _ hp
      nlinarith only [hh',sq_nonneg ((u.s a:ℝ)-(u.t b:ℝ))]
    exact_mod_cast hh''
  exact hs.trans (Nat.le_add_right _ _)

theorem Z_bound (E H : ℕ) :
    ((u.out Q a b E H).Z:ℝ)/unit Q a b ≤ (u.realize Q a b).Z q := by
  have := h.scale
  have := h.alpha
  have := h.hq
  rw [Triple.Z]
  change ((Q*(u.Tz a b-2*u.d)/u.α:ℕ):ℝ)/_ ≤ _
  apply (div_le_div_of_nonneg_right Nat.cast_div_le h.scale.le).trans
  apply le_trans _ (div_le_div_of_nonneg_right (sub_le_sub h.Tz_estimate.1 le_rfl)
    (show 0 ≤ (u.realize Q a b).α by simp only [realize]; positivity))
  rw [Nat.cast_mul,Nat.cast_sub h.Tz_nonneg,Nat.cast_mul,Nat.cast_ofNat]
  simp only [realize]
  apply le_of_eq
  field_simp

theorem base_bound (E H : ℕ) :
    (u.realize Q a b).base q (E/Q:ℝ) ≤ ((u.out Q a b E H).base : ℝ)/unit Q a b := by
  have := h.scale
  have := h.alpha
  have := h.hq
  have := h.delta
  rw [Triple.base]
  apply (add_le_add_right (div_le_div_of_nonneg_right (add_le_add_left h.Tz_estimate.2 _)
    (show 0 ≤ (u.realize Q a b).α by simp only [realize]; positivity)) _).trans
  simp only [out]
  apply le_trans _ (div_le_div_of_nonneg_right (ceil_ge _ _) h.scale.le)
  rw [h.x_eq,h.y_eq,h.h₁_eq,h.h₂_eq,h.T_eq]
  simp only [realize,W,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one]
  apply le_of_eq
  field_simp
  ring

end Data
end TripleNat

end Mediation.Planes
