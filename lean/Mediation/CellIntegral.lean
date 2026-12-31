import Mediation.CellChord

/-! Integrated error of a Gaussian chord. From d ≤ b and 0 ≤ b one
has |d| ≤ 2b - d. The integral of d is known exactly in terms of
the mass at the two endpoints and the desired interior point. -/

noncomputable section
namespace Mediation.Cell
open MeasureTheory Real
set_option maxHeartbeats 1300000

theorem density_int {h : ℝ} (hh : 0 < h) : Integrable (density h) :=
  (integrable_exp_neg_mul_sq hh).const_mul _

theorem density_one {h : ℝ} (hh : 0 < h) : (∫ t, density h t) = 1 := by
  unfold density
  rw [integral_const_mul,integral_gaussian,← sqrt_mul (by positivity)]
  have p := pi_pos
  rw [show h/π*(π/h) = 1 by field_simp,sqrt_one]

theorem kernel_int {h : ℝ} (hh : 0 < h) (u : ℝ) : Integrable (kernel u h) :=
  (density_int hh).const_mul _

theorem kernel_mass {h : ℝ} (hh : 0 < h) (u : ℝ) : (∫ t, kernel u h t) = exp (-u*h) := by
  unfold kernel
  rw [integral_const_mul,density_one hh,mul_one]

structure Test (f : ℝ → ℝ) (M : ℝ) : Prop where
  meas : AEStronglyMeasurable f volume
  bound : ∀ t, |f t| ≤ M

def expect (k f : ℝ → ℝ) := ∫ t : ℝ, k t * f t

theorem Test.int {f k : ℝ → ℝ} {M : ℝ} (h : Test f M) (i : Integrable k) :
    Integrable (fun t => k t * f t) :=
  i.mul_bdd h.meas (Filter.Eventually.of_forall (fun t => by
    rw [Real.norm_eq_abs]
    exact h.bound t))

theorem Test.difference {f k g : ℝ → ℝ} {M : ℝ} (h : Test f M) (i : Integrable k)
    (j : Integrable g) :
    |expect k f - expect g f| ≤ (∫ t, |k t - g t|) * M := by
  unfold expect
  rw [← integral_sub (h.int i) (h.int j),← integral_mul_const]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono ((h.int i).sub (h.int j)).abs ((i.sub j).abs.mul_const _)
  intro t
  change |k t*f t - g t*f t| ≤ |k t-g t| * M
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (h.bound t) (abs_nonneg _)

theorem Test.mix {f k g : ℝ → ℝ} {M : ℝ} (h : Test f M) (i : Integrable k)
    (j : Integrable g) (r s : ℝ) :
    expect (fun t => r*k t+s*g t) f = r*expect k f + s*expect g f := by
  unfold expect
  simp only [add_mul,mul_assoc]
  rw [integral_add ((h.int i).const_mul _) ((h.int j).const_mul _),
    integral_const_mul,integral_const_mul]

def between (u z y r s t : ℝ) := r*kernel u z t + s*kernel u y t

theorem between_int {z y : ℝ} (hz : 0 < z) (hy : 0 < y) (u r s : ℝ) :
    Integrable (between u z y r s) :=
  ((kernel_int hz u).const_mul r).add ((kernel_int hy u).const_mul s)

theorem between_mass {z y : ℝ} (hz : 0 < z) (hy : 0 < y) (u r s : ℝ) :
    (∫ t, between u z y r s t) = r*exp (-u*z) + s*exp (-u*y) := by
  unfold between
  rw [integral_add ((kernel_int hz u).const_mul _) ((kernel_int hy u).const_mul _),
    integral_const_mul,integral_const_mul,kernel_mass hz,kernel_mass hy]

theorem Blend.integrated {z x y r s u : ℝ} (h : Blend z x y r s)
    (hz : 0 < z) (hx : z ≤ x) (hy : x ≤ y) (hu : 0 ≤ u) :
    (∫ t, |kernel u x t - between u z y r s t|) ≤ variance z x y / 2 +
      (r*exp (-u*z) + s*exp (-u*y) - exp (-u*x)) := by
  have px := hz.trans_le hx
  have py := px.trans_le hy
  have v := variance_nonneg hx hy
  have a := kernel_int px u
  have b := between_int hz py u r s
  calc
    _ ≤ ∫ t, variance z x y / 2 * kernel u x t - (kernel u x t - between u z y r s t) := by
      apply integral_mono (a.sub b).abs ((a.const_mul _).sub (a.sub b))
      intro t
      have l := h.kernel_error hz hx hy u t
      change |kernel u x t - between u z y r s t| ≤ variance z x y / 2 * kernel u x t -
        (kernel u x t - between u z y r s t)
      unfold between
      exact abs_le.mpr ⟨by linarith only [mul_nonneg v (kernel_pos px u t).le],
        by linarith only [l]⟩
    _ ≤ _ := by
      have ab : Integrable (fun t => kernel u x t - between u z y r s t) := a.sub b
      rw [integral_sub (a.const_mul _) ab,integral_const_mul,integral_sub a b,
        kernel_mass px,between_mass hz py]
      have m := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) px.le)
      linarith only [mul_le_mul_of_nonneg_left m v]

theorem Blend.diagonal {z x y r s : ℝ} (h : Blend z x y r s)
    (hz : 0 < z) (hx : z ≤ x) (hy : x ≤ y) :
    (∫ t, |kernel 0 x t - between 0 z y r s t|) ≤ variance z x y / 2 := by
  simpa only [neg_zero,zero_mul,exp_zero,mul_one,h.unit,sub_self,add_zero] using
    h.integrated hz hx hy (le_refl 0)

theorem Blend.damped {z x y r s u : ℝ} (h : Blend z x y r s)
    (hz : 0 < z) (hx : z ≤ x) (hy : x ≤ y) (hu : 0 ≤ u) :
    (∫ t, |kernel u x t - between u z y r s t|) ≤ variance z x y := by
  linarith only [h.integrated hz hx hy hu,h.mass_error hz hx hy hu]

end Mediation.Cell
