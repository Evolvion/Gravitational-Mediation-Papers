import Mediation.TripleReal

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Recover all metric entries, determinants and edge solutions
at their exact real scales. -/
namespace TripleNat
open Mediation.Cell (pop)
variable {u : TripleNat} {Q a b E H : ℕ} {q : ℝ}

namespace Data
variable (h : Data u Q a b q)
include h

theorem scale : 0 < unit Q a b := by
  have := h.hq
  have := h.ha
  unfold unit
  positivity

theorem alpha : 0 < u.α := h.hq.trans_le h.hα

theorem delta : 0 < u.delta a b := Nat.add_pos_left h.hd _

theorem comp : 1-pop q = (b:ℝ)/(a+b) := by
  have := h.ha
  rw [h.hpop]
  field_simp
  ring

theorem x_eq : (u.realize Q a b).x = (u.x a b:ℝ)/unit Q a b := by
  have := h.ha
  have := h.hq
  simp only [realize,x,unit,Nat.cast_mul,Nat.cast_add]
  field_simp

theorem y_eq : (u.realize Q a b).y = (u.y a b:ℝ)/unit Q a b := by
  have := h.ha
  have := h.hq
  simp only [realize,y,unit,Nat.cast_mul,Nat.cast_add]
  field_simp

theorem s_eq : (u.realize Q a b).s q = (u.s a:ℝ)/unit Q a b := by
  rw [Triple.s,h.hpop]
  simp only [realize,s,unit,Nat.cast_mul]
  rw [div_mul_div_comm]

theorem t_eq : (u.realize Q a b).t q = (u.t b:ℝ)/unit Q a b := by
  rw [Triple.t,h.comp]
  simp only [realize,t,unit,Nat.cast_mul]
  rw [div_mul_div_comm]

theorem z_eq : (u.realize Q a b).z q = (a*u.r-b*u.l:ℝ)/unit Q a b := by
  rw [Triple.z,h.hpop]
  have := h.ha
  have := h.hq
  simp only [realize,unit]
  field_simp
  ring

theorem abs_z : |(u.realize Q a b).z q| = (u.z a b:ℝ)/unit Q a b := by
  rw [h.z_eq,abs_div,abs_of_pos h.scale,z,diff_eq,Nat.cast_mul,Nat.cast_mul]

theorem T_eq : (u.realize Q a b).T q = (u.T a b:ℝ)/unit Q a b := by
  rw [Triple.T,h.s_eq,h.t_eq]
  simp only [realize,T,Nat.cast_add]
  ring

theorem det_eq : (u.realize Q a b).det q = (u.det a b:ℝ)/unit Q a b ^ 2 := by
  have hh : u.d^2 ≤ u.s a*u.t b := by
    have hh := h.hd
    unfold det at hh
    omega
  rw [Triple.det,h.s_eq,h.t_eq,det,Nat.cast_sub hh,Nat.cast_mul,Nat.cast_pow]
  simp only [realize]
  ring

theorem delta_eq : (u.realize Q a b).Δ q = (u.delta a b:ℝ)/unit Q a b ^ 2 := by
  rw [Triple.Δ,h.det_eq,h.T_eq,TripleNat.delta,Nat.cast_add,Nat.cast_mul]
  simp only [realize]
  ring

theorem h₁_eq : (u.realize Q a b).h₁ q = (u.h₁ a b:ℝ)/u.delta a b := by
  have := h.scale
  have := h.delta
  rw [Triple.h₁,h.t_eq,h.x_eq,h.y_eq,h.delta_eq,TripleNat.h₁,Nat.cast_sub h.h₁]
  simp only [Nat.cast_mul,Nat.cast_add,realize]
  field_simp

theorem h₂_eq : (u.realize Q a b).h₂ q = (u.h₂ a b:ℝ)/u.delta a b := by
  have := h.scale
  have := h.delta
  rw [Triple.h₂,h.s_eq,h.x_eq,h.y_eq,h.delta_eq,TripleNat.h₂,Nat.cast_sub h.h₂]
  simp only [Nat.cast_mul,Nat.cast_add,realize]
  field_simp

theorem v₁_eq : (u.realize Q a b).v₁ q = (u.v₁ a b:ℝ)/u.delta a b := by
  have := h.scale
  have := h.delta
  rw [Triple.v₁,h.t_eq,h.x_eq,h.y_eq,h.delta_eq,v₁]
  simp only [Nat.cast_mul,Nat.cast_add,realize]
  field_simp

theorem v₂_eq : (u.realize Q a b).v₂ q = (u.v₂ a b:ℝ)/u.delta a b := by
  have := h.scale
  have := h.delta
  rw [Triple.v₂,h.s_eq,h.x_eq,h.y_eq,h.delta_eq,v₂]
  simp only [Nat.cast_mul,Nat.cast_add,realize]
  field_simp

theorem active : (u.realize Q a b).Active q := by
  have := h.hq
  have := h.hl
  have := h.hr
  have := h.scale
  have := h.hd
  constructor
  · simp only [realize]; positivity
  · simp only [realize]; positivity
  · rw [h.abs_z]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h.hc) h.scale.le
  · simp only [realize]; positivity
  · exact (one_le_div (show 0<(Q:ℝ) by positivity)).mpr (by exact_mod_cast h.hα)
  · rw [h.det_eq]; positivity
  · rw [h.h₁_eq]; positivity
  · rw [h.h₂_eq]; positivity

end Data
end TripleNat

end Mediation.Planes
