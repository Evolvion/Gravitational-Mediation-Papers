import Mediation.BandCoverage
import Mediation.BandLine

/-! Interpretation of the population and the boosted visibility.
The upward rounding of the squared visibility is common to both
branches of the proof. -/

noncomputable section
namespace Mediation.Band
open Mediation.Cell Mediation.Planes
open Real

namespace Corner

structure Valid (c : Corner) (w : ℝ) : Prop where
  line : c.line.Valid
  len : 3*c.line.n ≤ 16384
  pos : 0 < c.q
  low : 0 < c.ω
  cap : c.vis ≤ 1
  live : 0 < c.E
  unit : (c.E:ℚ)/Q ≤ c.norm
  boost_ge : w^2 ≤ (c.boost:ℝ)
  positive : 0 < w

variable {c : Corner} {w : ℝ}

theorem valid (hp : c.line.Valid) (hc : c.check = true)
    (hb : w^2 ≤ (c.boost:ℝ)) (hw : 0 < w) : c.Valid w := by
  rw [check,decide_eq_true_eq] at hc
  obtain ⟨a,b,d,e,f,g⟩ := hc
  exact ⟨hp,a,b,d,e,f,g,hb,hw⟩

theorem Valid.p_pos (h : c.Valid w) : 0 < c.p :=
  by have := Rat.num_pos.mpr h.pos; unfold p; omega

theorem r_pos (c : Corner) : 0 < c.r := c.q.den_pos

theorem Valid.q_eq (h : c.Valid w) : (c.q:ℝ) = (c.p:ℝ) / c.r := by
  rw [Rat.cast_def,p,r,← Int.cast_natCast c.q.num.toNat,Int.toNat_of_nonneg (Rat.num_nonneg.mpr h.pos.le)]

theorem Valid.population (h : c.Valid w) : pop c.q = (c.a:ℝ)/((c.a:ℝ)+c.b) := by
  have hp := h.p_pos
  have hr := r_pos c
  rw [pop,h.q_eq,a,b]
  push_cast
  field_simp
  ring

theorem Valid.norm_eq (h : c.Valid w) : (c.norm:ℝ) = 4*pop c.q*(1-pop c.q) := by
  have hb : (0:ℝ) < c.b := by exact_mod_cast pow_pos (r_pos c) 2
  rw [h.population,norm]
  push_cast
  field_simp
  ring

def transmission (c : Corner) (w : ℝ) := w * exp (-(rate:ℝ)*c.line.h)

theorem Valid.vis_bound (h : c.Valid w) : transmission c w ^ 2 ≤ (c.vis:ℝ) := by
  rw [transmission,mul_pow,vis,Rat.cast_mul]
  exact mul_le_mul h.boost_ge h.line.attenuation_bound (sq_nonneg _) ((sq_nonneg w).trans h.boost_ge)

theorem Valid.visibility (h : c.Valid w) : |transmission c w| ≤ 1 := by
  have hh : (c.vis:ℝ) ≤ 1 := by exact_mod_cast h.cap
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs,one_pow]
  exact h.vis_bound.trans hh

theorem Valid.rate_up (h : c.Valid w) :
    coherenceSq c.q (transmission c w) ≤ (c.E:ℝ)/Q := by
  have hh : (c.norm:ℝ) * (c.vis:ℝ) * Q ≤ (c.E:ℝ) := by
    simpa only [E,Rat.cast_mul,Rat.cast_natCast] using
      (Rat.cast_le (K := ℝ)).mpr (Nat.le_ceil (c.norm*c.vis*Q))
  rw [h.norm_eq,← le_div_iff₀ Qpos] at hh
  exact (mul_le_mul_of_nonneg_left h.vis_bound (mul_nonneg
    (mul_nonneg (by norm_num) (pop_nonneg _)) (complement_pos _).le)).trans hh

theorem Valid.rate_cap (h : c.Valid w) :
    (c.E:ℝ)/Q ≤ 4*pop c.q*(1-pop c.q) := by
  rw [← h.norm_eq]
  simpa only [Rat.cast_div,Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr h.unit

end Corner

end Mediation.Band
