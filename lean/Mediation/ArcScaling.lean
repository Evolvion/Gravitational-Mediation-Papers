import Mediation.ArcEntries

/-! Division-free normalization of the quadratic spectral terms.
Both projective and spectral denominators cancel before summation. -/

noncomputable section
namespace Mediation.ArcPoly
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

variable {g : Mesh} {y : ℝ} {m j : ℕ}

theorem weight_cast (h : Valid g) (m j : ℕ) :
    (weight g m j : ℝ) = eps m * (fac (j+m)/fac (j-m)) *
      ((g.b:ℝ)^2 * (1-u g^2))^(2*m+1) := by
  have hd : (j-m).factorial ∣ (j+m).factorial := Nat.factorial_dvd_factorial (by omega)
  have he : ((g.b:ℝ)^2*(1-u g^2)) = (g.b:ℝ)^2-(g.a:ℝ)^2 := by
    have := bpos h
    rw [u,div_pow];field_simp
  rw [weight,Nat.cast_mul,Nat.cast_mul,Nat.cast_div_charZero hd,Nat.cast_pow,
    Nat.cast_sub (Nat.pow_le_pow_left h.lt.le 2),Nat.cast_pow,Nat.cast_pow,he]
  simp [eps,fac]

theorem weight_scale (h : Valid g) (y : ℝ) (hm : m ≤ g.L) (hm' : m ≤ g.J) (j : ℕ) :
    (weight g m j:ℝ) * (den y^2*(1-cosine g y^2))^m * rowScale g y m ^ 2 =
      (scale g:ℝ) * den y^(2*g.L)*common g y m j := by
  have he : (g.b:ℝ)^(2*(g.L+g.J)+2) =
      ((g.b:ℝ)^2)^(2*m+1) * ((g.b:ℝ)^(g.L+g.J-2*m))^2 := by
    rw [← pow_mul,← pow_mul,← pow_add]
    congr 1
    omega
  have hd : den y^(2*g.L) = (den y^2)^m * (den y^(g.L-m))^2 := by
    rw [← pow_mul,← pow_mul,← pow_add]
    congr 1
    omega
  rw [scale,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,he,hd,common,weight_cast h,
    mul_pow,mul_pow,rowScale,mul_pow,mul_pow]
  ring

def multiplier (g : Mesh) (y : ℝ) := (unit:ℝ)*(scale g:ℝ)*den y^(2*g.L)

theorem multiplier_pos (h : Valid g) (hy : 0 ≤ y) : 0 < multiplier g y := by
  rw [multiplier,scale,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  have := unit_pos
  have := bpos h
  have := big_pos g
  have := den_pos hy
  positivity

theorem difference_cast (g : Mesh) (b : Bool) (j : ℕ) :
    (rounded g b j:ℝ) - tail g b = (unit:ℝ) * delta g b j := by
  have := unit_pos
  rw [delta,gamma];field_simp

theorem correction_models (h : Valid g) (hy : 0 ≤ y) (b : Bool) (hm : m ≤ j) (hj : j ≤ g.J) :
    Models y (correction g b m j)
      (multiplier g y * (delta g b j *
        (transform (2*m) (disk h) (row (support g) (forbidden g y b) (2*m)) (j-m))^2)) := by
  rw [correction,projected h hy b hm]
  apply (((constant _ _).mul ((sine_models g hy).pow m)).mul
    (row_models h hy b hm hj).square).change
  rw [Int.cast_mul,Int.cast_sub,Int.cast_natCast,difference_cast,mul_pow _ (series _ _ _ _ _) 2]
  by_cases hl : m ≤ g.L
  · rw [multiplier]
    linear_combination (unit:ℝ)*delta g b j*series h y b m j^2 *
      weight_scale h y hl (hm.trans hj) j
  rw [series_empty h y b j (by omega : g.L < m)]
  ring

end Mediation.ArcPoly
