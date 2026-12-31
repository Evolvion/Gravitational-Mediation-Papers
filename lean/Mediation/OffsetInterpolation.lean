import Mediation.OffsetChord

/-! Quadratic interpolation of the centered Fourier polynomial. The
centering only changes its phase and reduces the certified remainder. -/

noncomputable section
namespace Mediation.Planes.Offset
open Finset
set_option maxHeartbeats 2600000

def centered (v : List ℤ) (t : ℝ) :=
  ∑ i : Fin v.length, (v[i.val]:ℂ) * unit (((i.val:ℝ)-(v.length/2:ℕ))*t)

theorem centered_norm (v : List ℤ) (t : ℝ) :
    ‖centered v t‖ = ‖series v (unit t)‖ := by
  have he : centered v t = series v (unit t) * unit (-((v.length/2:ℕ):ℝ)*t) := by
    rw [centered,series,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [sub_eq_add_neg,add_mul,unit_add,unit_pow,mul_assoc]
  rw [he,norm_mul,unit_norm,mul_one]

theorem term_chord (x : ℤ) (k a b t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ‖((1-t:ℝ):ℂ)*((x:ℂ)*unit (k*a)) + (t:ℂ)*((x:ℂ)*unit (k*b)) -
        (x:ℂ)*unit (k*((1-t)*a+t*b))‖ ≤ (b-a)^2 * (|(x:ℝ)| * k^2) / 8 := by
  rw [show k*((1-t)*a+t*b) = (1-t)*(k*a)+t*(k*b) by ring,mul_left_comm,
    mul_left_comm (t:ℂ),← mul_add,← mul_sub,norm_mul]
  apply (mul_le_mul_of_nonneg_left (unit_chord (k*a) (k*b) t ht hu)
    (norm_nonneg _)).trans_eq
  rw [Complex.norm_intCast]
  ring

theorem centered_chord (v : List ℤ) (a b t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ‖((1-t:ℝ):ℂ)*centered v a + (t:ℂ)*centered v b -
        centered v ((1-t)*a+t*b)‖ ≤ (b-a)^2 * (moment v : ℝ) / 8 := by
  unfold centered
  rw [moment_eq,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib,mul_sum,sum_div]
  apply norm_sum_le_of_le
  intro i _
  exact term_chord _ _ a b t ht hu

theorem series_chord (v : List ℤ) (a b t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ‖series v (unit ((1-t)*a+t*b))‖ ≤
      max ‖series v (unit a)‖ ‖series v (unit b)‖ + (b-a)^2 * (moment v:ℝ)/8 := by
  simp only [← centered_norm]
  let M := max ‖centered v a‖ ‖centered v b‖
  let z := ((1-t:ℝ):ℂ)*centered v a + (t:ℂ)*centered v b
  have hz : ‖z‖ ≤ M := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ht,
      Real.norm_of_nonneg (sub_nonneg.mpr hu)]
    apply (add_le_add (mul_le_mul_of_nonneg_left (show ‖centered v a‖ ≤ M from le_max_left _ _)
      (sub_nonneg.mpr hu)) (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)).trans_eq
    unfold M
    ring
  apply (norm_le_norm_sub_add _ z).trans
  rw [norm_sub_rev,add_comm]
  exact add_le_add hz (centered_chord v a b t ht hu)

theorem frequency_chord (v : List ℤ) (n w : ℝ) {δ ν : ℝ} (hd : 0 < δ)
    (hl : w ≤ ν) (hr : ν ≤ w+δ) :
    ‖series v (unit (-ν/n))‖ ≤
      max ‖series v (unit (-w/n))‖ ‖series v (unit (-(w+δ)/n))‖ +
      (δ/n)^2 * (moment v:ℝ)/8 := by
  have ht := div_nonneg (sub_nonneg.mpr hl) hd.le
  have hu : (ν-w)/δ ≤ 1 := (div_le_one hd).mpr (by linarith)
  have he := series_chord v (-w/n) (-(w+δ)/n) _ ht hu
  rw [show (1-(ν-w)/δ)*(-w/n)+(ν-w)/δ*(-(w+δ)/n) = -ν/n by
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    congr 1
    field_simp
    ring,
    show (-(w+δ)/n- -w/n)^2 = (δ/n)^2 by ring] at he
  exact he

end Mediation.Planes.Offset
