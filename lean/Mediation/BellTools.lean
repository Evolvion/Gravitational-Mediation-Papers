import Mediation.Bell

noncomputable section
namespace Mediation.Bell
open Real

set_option maxHeartbeats 1600000

def factor (C k x y r s : ℝ) : ℂ :=
  Complex.exp (Complex.ofReal (-(C/2 * ((x-r)^2+(y-s)^2+2*k*(x-r)*(y-s))))+
    Complex.ofReal (k*(x*y-r*s))*Complex.I)

def complexScore (C k L δ a b t : ℝ) : ℂ :=
  ∑ i, ∑ j, ∑ r, ∑ s,
    (amp a b t i j : ℂ)*amp a b t r s *
    factor C k (ax L i) (byPath L δ j) (ax L r) (byPath L δ s) *
    ↑(Z i r*(Bob t 1 j s+Bob t (-1) j s)+X i r*(Bob t 1 j s-Bob t (-1) j s))

theorem real_score (C k L δ a b t : ℝ) :
    (complexScore C k L δ a b t).re = chsh (output a b t (kernel C k L δ)) t := by
  simp only [complexScore, Complex.re_sum, chsh, output, kernel, dephase, factor,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    mul_zero, add_zero, zero_add, sub_zero, Complex.exp_re, Complex.add_re,
    Complex.add_im, Complex.I_re, Complex.I_im, mul_one]

theorem complex_violation (C k δ a b t : ℝ) (j : ℕ) (reg : Region C k j δ)
    (ha : a^2=1/6) (hb : b^2=5/6) (ht : 0 ≤ t) (ht2 : 2*t^2=1) :
    2.03057 < (complexScore C k (j*δ) δ a b t).re := by
  rw [real_score]
  exact raw_violation C k δ a b t j reg ha hb ht ht2

theorem classical_point (x y u v : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |x*(u+v)+y*(u-v)| ≤ 2 := by
  calc |x*(u+v)+y*(u-v)| ≤ |x*(u+v)|+|y*(u-v)| := abs_add_le _ _
       _ ≤ 1*|u+v|+1*|u-v| := by
          rw [abs_mul,abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hy (abs_nonneg _))
       _ ≤ 2 := by
          obtain ⟨hl,hh⟩ := abs_le.mp hu
          obtain ⟨h1,h2⟩ := abs_le.mp hv
          rcases le_total 0 (u+v) with ha|ha <;>
            rcases le_total 0 (u-v) with hb|hb <;>
            simp [abs_of_nonneg,abs_of_nonpos,ha,hb] <;> linarith

theorem classical_mixture {ι : Type*} (F : Finset ι) (p x y u v : ι → ℝ)
    (hp : ∀ i ∈ F, 0 ≤ p i) (hn : ∑ i ∈ F, p i=1)
    (hx : ∀ i ∈ F, |x i| ≤ 1) (hy : ∀ i ∈ F, |y i| ≤ 1)
    (hu : ∀ i ∈ F, |u i| ≤ 1) (hv : ∀ i ∈ F, |v i| ≤ 1) :
    |∑ i ∈ F, p i*(x i*(u i+v i)+y i*(u i-v i))| ≤ 2 := by
  apply (Finset.abs_sum_le_sum_abs _ F).trans
  calc
    _ ≤ ∑ i ∈ F, p i*2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (hp i hi)]
      exact mul_le_mul_of_nonneg_left
        (classical_point _ _ _ _ (hx i hi) (hy i hi) (hu i hi) (hv i hi)) (hp i hi)
    _ = 2 := by rw [← Finset.sum_mul,hn,one_mul]

/-- Each paired block has at least the Dirichlet-energy deficit in this formula. -/
theorem edge (u v c s : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : c^2+s^2=1) :
    (u^2+v^2)*c+2*u*v*s ≤
       √2*(u^2+v^2)-(√2-1)*(u-v)^2 := by
  let a := u^2+v^2
  let b := 2*u*v
  have ha : 0 ≤ b := by unfold b; positivity
  have hab : b ≤ a := by unfold a b; nlinarith [sq_nonneg (u-v)]
  have he := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h : 0 ≤ √2-1 := by nlinarith [Real.sqrt_nonneg 2]
  have h0 : (a*c+b*s)^2 ≤ a^2+b^2 := by
    linarith only [congrArg (fun w : ℝ => (a^2+b^2)*w) ht, sq_nonneg (b*c-a*s)]
  have h1 : a^2+b^2 ≤ (a+(√2-1)*b)^2 := by
    linarith only [congrArg (fun w : ℝ => b^2*w) he,
      mul_nonneg (mul_nonneg h ha) (sub_nonneg.mpr hab)]
  have hp : 0 ≤ a+(√2-1)*b := add_nonneg (by unfold a; positivity) (mul_nonneg h ha)
  have h2 := le_of_sq_le_sq (h0.trans h1) hp
  unfold a b at h2
  linarith only [h2]

/-- Quantitative lower estimate for the large-grid visibility. -/
theorem visibility (u : ℝ) (h : u ≤ 147/1000) :
    1/4 ≤ exp (-(3*π*u)) := by
  have h0 : 1/2 ≤ exp (-(693/1000)) := by
    have hh := Real.exp_bound (x := -(693/1000)) (by norm_num) (n:=9) (by decide)
    have H := (abs_le.mp hh).1
    norm_num [Finset.sum_range_succ,Nat.factorial] at H
    linarith only [H]
  have hh : -(693/1000) + -(693/1000) ≤ -(3*π*u) := by
    linarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le,Real.pi_lt_d4]
  apply le_trans _ (Real.exp_monotone hh)
  rw [Real.exp_add]
  nlinarith only [h0]

/-- After localization of the Fourier measurement. The normal tail estimates
and convergence to these four numbers are separate analytic inputs. -/
theorem fourier_margin (A D E G a b u : ℝ) (hu : u ≤ 147/1000)
    (ha : 0.970 ≤ a) (hb : b ≤ 1/10^8) (hA : a ≤ A) (hD : D ≤ b)
    (hE : E=(1-A-D)/2) (hG : exp (-(3*π*u))*(a-b) ≤ G) :
    2.00061 < 2*((A-E)*(63/65)+G*(16/65)+E-D) := by
  have hm := mul_le_mul_of_nonneg_right (visibility u hu)
    (show 0 ≤ a-b by linarith)
  linarith

end Mediation.Bell
