import Mediation.ArcLegendre
import Mediation.ArcProjection

/-! Interpretation of the packed polynomial for a complete transformed
row. The common integer factorial is divisible by every denominator. -/

noncomputable section
namespace Mediation.ArcPoly
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

variable {g : Mesh} {y : ℝ} {m j l : ℕ}

theorem big_pos (g : Mesh) : 0 < (big g:ℝ) := by
  exact_mod_cast Nat.mul_pos (Nat.factorial_pos (g.L+g.J)) (Nat.factorial_pos g.L)

theorem entry_models (hy : 0 ≤ y) (b : Bool) (hm : m ≤ l) (hl : l ≤ g.L) (hj : m ≤ g.J) :
    Models y (entry g b m l)
      ((big g:ℝ) * den y^(g.L-m) * (ratio l m * P g y l m * coeff g y b l m)) := by
  have hd : (l+m).factorial * l.factorial ∣ big g :=
    Nat.mul_dvd_mul (Nat.factorial_dvd_factorial (by omega)) (Nat.factorial_dvd_factorial hl)
  let f := big g / ((l+m).factorial*l.factorial) * (l-m).factorial
  apply ((((nat_models y f).mul ((t_models y).pow (g.L-l))).mul
    (raw_models g hy l m)).mul (coeff_models g y b l m)).change
  rw [show g.L-m = g.L-l+(l-m) by omega,pow_add]
  have hf : (f:ℝ) = (big g:ℝ) / (fac (l+m)*fac l) * fac (l-m) := by
    rw [show f = _ * (l-m).factorial from rfl,Nat.cast_mul,Nat.cast_div_charZero hd,Nat.cast_mul]
    rfl
  rw [hf,ratio]
  have := fac_pos l
  have := fac_pos (l+m)
  field_simp

def rowScale (g : Mesh) (y : ℝ) (m : ℕ) :=
  (g.b:ℝ)^(g.L+g.J-2*m)*(big g:ℝ)*den y^(g.L-m)

theorem row_models (h : Valid g) (hy : 0 ≤ y) (b : Bool) (hm : m ≤ j) (hj : j ≤ g.J) :
    Models y (rowSum g b m j) (rowScale g y m * series h y b m j) := by
  rw [series,support,Finset.mul_sum,rowSum]
  apply total_models
  intro l hl
  have hl' : l ≤ g.L := by omega
  rw [pieces]
  split
  · rename_i hml
    apply ((constant _ _).mul (entry_models hy b hml hl' (hm.trans hj))).change
    rw [row_scaled h hm hml hj hl',rowScale]
    ring
  simpa only [mul_zero] using zero_models y

theorem series_empty (h : Valid g) (y : ℝ) (b : Bool) (j : ℕ) (hm : g.L < m) :
    series h y b m j = 0 := by
  apply Finset.sum_eq_zero
  intro l hl
  rw [support,Finset.mem_range] at hl
  rw [pieces,ite_eq_right (by omega)]

end Mediation.ArcPoly
