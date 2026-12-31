import Mediation.ArcForbidden

/-! The norm term of the certificate, with its extra nonaxial
coordinate in degree one when the first two degrees are removed. -/

noncomputable section
namespace Mediation.ArcPoly
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

variable {g : Mesh} {y : ℝ}

def support (g : Mesh) := Finset.range (g.L+1)

theorem sine_pos (h : Valid g) (hy : 0 ≤ y) : 0 < 1-cosine g y^2 := by
  obtain ⟨hl,hr⟩ := between h hy
  nlinarith only [hl,hr]

theorem sine_models (g : Mesh) (hy : 0 ≤ y) :
    Models y (sineSq g) (den y^2*(1-cosine g y^2)) := by
  have he : den y^2*(1-cosine g y^2) = den y*den y-num g y*num g y := by
    have := den_pos hy
    rw [cosine,div_pow]
    field_simp
  rw [he]
  exact ((t_models y).mul (t_models y)).sub ((r_models g y).mul (r_models g y))

theorem low_norm (h : Valid g) (hy : 0 ≤ y) (b : Bool) (l : ℕ) :
    ‖lowMode g y b l‖^2 = coeff g y b l 0 ^ 2 +
      (if l = 1 then (1-cosine g y^2)*coeff g y b l 1 ^ 2 else 0) := by
  rw [lowMode,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    coordinate,norm_smul,norm_smul,e_norm,e_norm,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_one,mul_one,sq_abs,sq_abs]
  have he : e 2 0 = 0 := by simp [e,lp.single_apply]
  rw [he,mul_zero,mul_zero,mul_zero,add_zero]
  split <;> simp [mul_pow,Real.sq_sqrt (sine_pos h hy).le]

theorem forbidden_norm (h : Valid g) (hy : 0 ≤ y) (b : Bool) (l : ℕ) :
    ‖forbidden g y b l‖^2 = coeff g y b l 0 ^ 2 + (if l = 1 then
      (if g.p = 2 then (1-cosine g y^2)*coeff g y b 1 1 ^ 2 else 0) else 0) := by
  have := h.cut
  rw [forbidden]
  split
  · rw [low_norm h hy]
    by_cases hl : l = 1
    · simp [hl,show g.p = 2 by omega]
    simp [hl]
  have hu : ‖zonalVector l (cosine g y)‖ = 1 := zonal_unit l (direction h hy)
  rw [norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs]
  by_cases hl : l = 1
  · simp [show g.p ≠ 2 by omega]
  simp [hl]

theorem diagonal_models (h : Valid g) (hy : 0 ≤ y) (b : Bool) :
    Models y (diagonal g b)
      (den y^(2*g.L)*amplitude (support g) (forbidden g y b)) := by
  let base := ∑ l ∈ support g, coeff g y b l 0^2
  let extra := if g.p = 2 then (1-cosine g y^2)*coeff g y b 1 1^2 else 0
  have he : amplitude (support g) (forbidden g y b) = base + extra := by
    have hl : 1 ∈ support g := Finset.mem_range.mpr (by have := h.length;omega)
    simp only [amplitude,forbidden_norm h hy,Finset.sum_add_distrib,Finset.sum_ite_eq',
      ite_eq_left hl,base,extra]
  have hb : Models y (total (fun l => square (coef g b l 0)) (g.L+1)) base :=
    total_models (g := fun l => coeff g y b l 0^2) _ fun l _ =>
      (coeff_models g y b l 0).square
  have hd : Models y (if g.p = 2 then sineSq g * square (coef g b 1 1) else C 0)
      (den y^2*extra) := by
    unfold extra
    split
    · rw [← mul_assoc]
      exact (sine_models g hy).mul (coeff_models _ _ _ _ _).square
    simpa using constant y 0
  have hp : den y^(2*g.L) = den y^(2*(g.L-1)) * den y^2 := by
    rw [← pow_add,show 2*(g.L-1)+2 = 2*g.L by have := h.length;omega]
  rw [he,hp,mul_assoc,mul_add,sq (den y)]
  exact ((t_models y).pow _).mul ((((t_models y).mul (t_models y)).mul hb).add
    (by simpa only [sq (den y)] using hd))

end Mediation.ArcPoly
