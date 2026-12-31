import Mediation.OffsetSpectrum

/-! A decreasing bound on an entire half-line. The attenuation absorbs
one or two finite differences, including exact alias frequencies. -/

noncomputable section
namespace Mediation.Planes.Offset
open Finset
set_option maxHeartbeats 2600000

theorem difference_factor (t : ℝ) :
    |t| * attenuation t ≤ ‖1-unit t‖ ∧ |t|^2*attenuation t ≤ ‖1-unit t‖^2 := by
  have ha := attenuation_le t
  have hn := attenuation_nonneg t
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (norm_nonneg _)
    rw [mul_pow,← attenuation_exact]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hn ha (by decide)) (by positivity)
  · apply (sq_le_sq₀ (by positivity) (sq_nonneg _)).mp
    rw [mul_pow,← pow_mul,← pow_mul,show 2*2=4 by decide,← attenuation_exact]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hn ha (by decide)) (by positivity)

theorem tail_terms (v : List ℤ) (t : ℝ) :
    attenuation t * ‖series v (unit t)‖ ≤ (mass v:ℝ) ∧
    |t| * (attenuation t * ‖series v (unit t)‖) ≤ (mass (diff v):ℝ) ∧
    |t|^2 * (attenuation t * ‖series v (unit t)‖) ≤ (mass (diff (diff v)):ℝ) := by
  have hh := difference_factor t
  refine ⟨(mul_le_of_le_one_left (norm_nonneg _) (attenuation_le t)).trans
    (series_bound _ (unit_norm t)),?_,?_⟩
  · rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right hh.1 (norm_nonneg _)).trans
    rw [← norm_mul,← series_diff]
    exact series_bound _ (unit_norm t)
  · rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right hh.2 (norm_nonneg _)).trans
    rw [sq,mul_assoc,← norm_mul,← norm_mul,← series_diff,← series_diff]
    exact series_bound _ (unit_norm t)

variable {Q : ℕ} {lo hi n : ℤ} {A : ℤ → ℝ} {X : ℤ → ℤ}

theorem tail_real (v : List ℤ) {w ν : ℝ} (hn : 0 < n) (hw : 0 < w) (hν : w ≤ ν) :
    attenuation (-ν/n) * ‖series v (unit (-ν/n))‖ ≤
      min (mass v:ℝ) (min ((n:ℝ)*mass (diff v)/w) ((n:ℝ)^2*mass (diff (diff v))/w^2)) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have ht : 0 < ν := hw.trans_le hν
  have hh := tail_terms v (-ν/n)
  rw [abs_div,abs_neg,abs_of_pos ht,abs_of_pos hp] at hh
  have h : 0 ≤ attenuation (-ν/n) * ‖series v (unit (-ν/n))‖ :=
    mul_nonneg (attenuation_nonneg _) (norm_nonneg _)
  refine le_min hh.1 (le_min ?_ ?_)
  · apply (le_div_iff₀ hw).mpr
    apply (mul_le_mul_of_nonneg_left hν h).trans
    have hu := hh.2.1
    field_simp at hu
    rw [neg_div]
    linarith only [hu]
  · apply (le_div_iff₀ (sq_pos_of_pos hw)).mpr
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hν 2) h).trans
    have hu := hh.2.2
    field_simp at hu
    rw [neg_div]
    linarith only [hu]

theorem tail_sound (h : Rounded Q lo hi A X) (hn : 0 < n) {w : ℚ} (hw : 0 < w)
    {ν : ℝ} (hν : (w:ℝ) ≤ ν) :
    ‖spectrum n (Ico lo hi) A ν‖ ≤ (tail Q n (table (sample lo hi X)) w : ℝ) := by
  apply (spectrum_rounded h n ν).trans
  unfold tail table
  dsimp only
  push_cast
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add_left (tail_real _ hn (by exact_mod_cast hw) hν) _

end Mediation.Planes.Offset
