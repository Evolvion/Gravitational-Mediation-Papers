import Mediation.TripleRoundUpper

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Downward bounds on the two Hermiticity penalties. -/
namespace TripleNat
open Mediation.Cell (pop)
variable {u : TripleNat} {Q a b E H : ℕ} {q : ℝ}

namespace Data
variable (h : Data u Q a b q)
include h

theorem center_eq :
    (if 0 ≤ (u.realize Q a b).z q then (u.realize Q a b).s q else (u.realize Q a b).t q) =
      (u.center a b:ℝ)/unit Q a b := by
  simp only [h.z_eq,h.s_eq,h.t_eq,le_div_iff₀ h.scale,zero_mul,sub_nonneg,center]
  by_cases hs : b*u.l ≤ a*u.r
  · rw [ite_eq_left hs,ite_eq_left (by exact_mod_cast hs)]
  rw [ite_eq_right hs,ite_eq_right (by exact_mod_cast hs)]

theorem C₁_bound (E H : ℕ) :
    ((u.out Q a b E H).C₁ : ℝ)/unit Q a b ≤ (u.realize Q a b).C₁ q := by
  rw [Triple.C₁,h.center_eq,h.abs_z,h.det_eq]
  simp only [out,realize]
  apply (div_le_div_of_nonneg_right Nat.cast_div_le h.scale.le).trans
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  apply le_of_eq
  by_cases hc : u.c = 0
  · simp [hc]
  have := h.scale
  have := h.alpha
  have := h.hq
  have := h.hd
  field_simp

theorem C₂_bound (E H : ℕ) :
    ((u.out Q a b E H).C₂ : ℝ)/unit Q a b ≤ (u.realize Q a b).C₂ q := by
  rw [Triple.C₂,h.s_eq,h.t_eq,h.det_eq]
  simp only [out,realize]
  apply (div_le_div_of_nonneg_right Nat.cast_div_le h.scale.le).trans
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  apply le_of_eq
  have := h.scale
  have := h.alpha
  have := h.hq
  have hs : 0 < u.s a := Nat.mul_pos h.ha h.hl
  field_simp

theorem O_bound (E H : ℕ) :
    |(u.realize Q a b).O q (E/Q:ℝ) - ((u.out Q a b E H).O : ℝ)/Q| ≤ 1/(Q:ℝ) := by
  have := h.scale
  have := h.alpha
  have := h.hq
  have := h.delta
  let num := 2*((u.α^2-Q^2)*u.d*(u.delta a b)^2+E*Q*u.c*u.h₁ a b*u.h₂ a b)
  let den := (a+b)*Q*u.α*(u.delta a b)^2
  have he : (u.realize Q a b).O q (E/Q:ℝ) = ((num:ℝ)/den)/Q := by
    have := h.ha
    have hh := Nat.pow_le_pow_left h.hα 2
    rw [Triple.O,h.h₁_eq,h.h₂_eq]
    simp only [num,den,realize,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_sub hh,
      Nat.cast_ofNat,unit]
    field_simp
  rw [he]
  change |((num:ℝ)/den)/Q - ((num/den:ℕ):ℝ)/Q| ≤ _
  rw [← sub_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ (Q:ℝ)),
    abs_of_nonneg (sub_nonneg.mpr Nat.cast_div_le)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [floor_cost num den]

end Data

theorem sound (u : TripleNat) (_hp : 0 < q) (hq : 0 < Q) (ha : 0 < a) (hb : 0 < b)
    (hpop : pop q = (a:ℝ)/(a+b)) (_he : 0 < E) (hh : E*Q ≤ H^2)
    (hv : u.valid Q a b = true) : Sound u Q a b E H q := by
  by_cases hl : u.l = 0
  · simp only [valid,hl,ite_true,decide_eq_true_eq] at hv
    have hu : u = empty Q := by
      obtain ⟨l,r,c,d,α⟩ := u
      simp only [mk.injEq,empty]
      exact ⟨hl,hv⟩
    rw [hu]
    exact empty_sound hq
  simp only [valid,hl,ite_false,decide_eq_true_eq] at hv
  obtain ⟨hr,hc,hα,hd,h₁,h₂⟩ := hv
  have h : Data u Q a b q :=
    ⟨hq,ha,hb,hpop,Nat.pos_of_ne_zero hl,hr,hc,hα,hd,h₁,h₂⟩
  exact ⟨Or.inr h.active,h.base_bound E H,h.Z_bound E H,h.Y_bound E H,
    h.D_bound hh,h.C₁_bound E H,h.C₂_bound E H,h.O_bound E H⟩

end TripleNat

end Mediation.Planes
