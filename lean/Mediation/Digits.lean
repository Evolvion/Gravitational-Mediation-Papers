import Mediation.PackedProof

/-! Coefficient recovery without a no-carry assumption. A bound on the
sum of absolute coefficients gives uniqueness of every recovered digit. -/

noncomputable section
namespace Mediation.ArcPoly

theorem radix_pos : 0 < radix := by unfold radix; positivity

theorem digits_step {n : ℕ} {k : ℤ} (h : smallDigits n k = true) :
    2*(k%radix) < radix ∧ smallDigits (n-1) (k/radix) = true := by
  cases n with
  | zero =>
    simp [smallDigits] at h
    subst k
    simp [smallDigits,radix_pos]
  | succ n => simpa [smallDigits] using h

theorem digit_unique {c d k : ℤ} (he : k = c + radix*d)
    (hc : 2*|c| < radix) (hk : 2*(k%radix) < radix) :
    c = k%radix ∧ d = k/radix := by
  have hz := Int.emod_nonneg k radix_pos.ne'
  have hu := Int.emod_add_mul_ediv k radix
  have h : d = k/radix := by
    rcases lt_trichotomy d (k/radix) with hl | hl | hl
    · have h' := mul_le_mul_of_nonneg_left (show d+1 ≤ k/radix by omega) radix_pos.le
      linarith only [h',he,hu,hc,le_abs_self c,hz,radix_pos]
    · exact hl
    · have h' := mul_le_mul_of_nonneg_left (show k/radix+1 ≤ d by omega) radix_pos.le
      linarith only [h',he,hu,hc,neg_le_abs c,hk]
  exact ⟨by rw [h] at he; linarith only [hu,he],h⟩

variable {I : Type} [Fintype I]

def low (a : I → ℤ) (d : I → ℕ) := ∑ i, if d i = 0 then a i else 0
def high (a : I → ℤ) (d : I → ℕ) (i : I) := if d i = 0 then 0 else a i

theorem low_bound (a : I → ℤ) (d : I → ℕ) : |low a d| ≤ ∑ i, |a i| := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  split <;> simp

theorem high_bound (a : I → ℤ) (d : I → ℕ) : ∑ i, |high a d i| ≤ ∑ i, |a i| := by
  refine Finset.sum_le_sum fun i _ => ?_
  unfold high
  split <;> simp

theorem code_split (a : I → ℤ) (d : I → ℕ) :
    ∑ i, a i * radix ^ d i = low a d + radix * ∑ i, high a d i * radix ^ (d i - 1) := by
  rw [low,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases he : d i with
  | zero => simp [high,he]
  | succ k => simp [high,he,pow_succ]; ring

theorem real_split (a : I → ℤ) (d : I → ℕ) (y : ℝ) :
    ∑ i, (a i:ℝ) * y ^ d i =
      low a d + y * ∑ i, (high a d i:ℝ) * y ^ (d i - 1) := by
  rw [low,Int.cast_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases he : d i with
  | zero => simp [high,he]
  | succ k => simp [high,he,pow_succ]; ring

theorem decode {y : ℝ} (hy : 0 ≤ y) (D n : ℕ) (a : I → ℤ) (d : I → ℕ)
    (hd : ∀ i, d i ≤ D) {k : ℤ} (he : k = ∑ i, a i * radix ^ d i)
    (h : smallDigits n k = true) (hm : 2 * ∑ i, |a i| < radix) :
    ((k%radix:ℤ):ℝ) ≤ ∑ i, (a i:ℝ) * y ^ d i := by
  induction D generalizing n a d k with
  | zero =>
    have hh : ∀ i, d i = 0 := fun i => Nat.eq_zero_of_le_zero (hd i)
    simp only [hh,pow_zero,mul_one] at he ⊢
    obtain ⟨hc,_⟩ := digit_unique (c := ∑ i, a i) (d := 0) (k := k) (by simpa using he)
      (by linarith only [hm,Finset.abs_sum_le_sum_abs a Finset.univ]) (digits_step h).1
    rw [← hc,Int.cast_sum]
  | succ D ih =>
    rw [code_split] at he
    obtain ⟨h0,h1⟩ := digits_step h
    obtain ⟨hc,he'⟩ := digit_unique he (by linarith only [hm,low_bound a d]) h0
    have hh := ih (n-1) (high a d) (fun i => d i - 1) (fun i => Nat.sub_le_iff_le_add.mpr (hd i))
      he'.symm h1 (by linarith only [hm,high_bound a d])
    rw [real_split,hc]
    apply le_add_of_nonneg_right
    apply mul_nonneg hy
    refine le_trans ?_ hh
    exact_mod_cast Int.emod_nonneg _ radix_pos.ne'

theorem Models.positive {p : Pack} {x y : ℝ} (h : Models y p x) (hy : 0 ≤ y)
    {n : ℕ} (ht : good p n = true) : 0 < x := by
  obtain ⟨I,_,a,d,he,rfl,hm⟩ := h
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨D,hD⟩ := Finite.bddAbove_range d
  exact lt_of_lt_of_le (Int.cast_pos.mpr ht.1.2) (decode hy D n a d
    (fun i => hD ⟨i,rfl⟩) he ht.2 (by linarith only [hm,ht.1.1]))

end Mediation.ArcPoly
