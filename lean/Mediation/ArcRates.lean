import Mediation.ArcGrid

/-! The retained spectral reciprocals are rounded upward. Every
higher level is covered by one common upper bound per sign. -/

noncomputable section
namespace Mediation.ArcPoly
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

variable {g : Mesh}

def rate (g : Mesh) (b : Bool) (j : ℕ) := lambda - (sign b:ℝ) * (u g)^(2*j+1)
def gamma (g : Mesh) (b : Bool) : ℝ := (tail g b : ℝ) / unit
def delta (g : Mesh) (b : Bool) (j : ℕ) : ℝ :=
  (rounded g b j:ℝ) / unit - gamma g b

theorem plus_zero (h : Valid g) : rate g false 0 < 0 := by
  simpa [rate,sign] using sub_neg.mpr h.above

theorem rate_pos (h : Valid g) (b : Bool) (j : ℕ) (hj : b = true ∨ 0 < j) : 0 < rate g b j := by
  cases b with
  | true =>
    have := upos h
    simp only [rate,sign,ite_true,Int.cast_neg,Int.cast_one,neg_one_mul,sub_neg_eq_add]
    exact add_pos lambda_pos (by positivity)
  | false =>
    have h' : 0 < j := hj.resolve_left (by decide)
    have hl := (pow_le_pow_of_le_one (upos h).le (ult h).le
      (show 3 ≤ 2*j+1 by omega)).trans_lt h.below
    simpa [rate,sign] using sub_pos.mpr hl

theorem rate_ne (h : Valid g) (b : Bool) (j : ℕ) : rate g b j ≠ 0 := by
  by_cases hh : b = true ∨ 0 < j
  · exact (rate_pos h _ _ hh).ne'
  obtain ⟨hb,hj⟩ := not_or.mp hh
  rw [Bool.eq_false_iff.mpr hb,Nat.eq_zero_of_not_pos hj]
  exact (plus_zero h).ne

theorem upward (a b : ℤ) (hb : b ≠ 0) : (a:ℝ) / (b:ℝ) ≤ ((a/b+1:ℤ):ℝ) := by
  rcases lt_or_gt_of_ne hb with h|h
  · apply (div_le_iff_of_neg (show (b:ℝ) < 0 by exact_mod_cast h)).mpr
    exact_mod_cast (show (a/b+1)*b ≤ a by linarith [Int.ediv_mul_le a hb])
  · apply (div_le_iff₀ (Int.cast_pos.mpr h)).mpr
    exact_mod_cast (Int.lt_ediv_add_one_mul_self a h).le

theorem rounded_ge (h : Valid g) (b : Bool) (j : ℕ) :
    1 / rate g b j ≤ (rounded g b j:ℝ) / unit := by
  let v : ℤ := (g.b^(2*j+1) : ℕ)
  let d := levelN*v - sign b * unit * (g.a^(2*j+1) : ℕ)
  have he : (d:ℝ) = rate g b j * unit * v := by
    have hu := unit_pos
    have hb := bpos h
    unfold d rate lambda u v
    push_cast
    rw [div_pow]
    field_simp
  have hv : 0 < (v:ℝ) := by
    unfold v
    push_cast
    exact pow_pos (bpos h) _
  have hd : d ≠ 0 := by
    have hh := mul_ne_zero (mul_ne_zero (rate_ne h b j) unit_pos.ne') hv.ne'
    rw [← he] at hh
    exact_mod_cast hh
  apply (le_div_iff₀ unit_pos).mpr
  apply le_trans _ (upward (unit^2*v) d hd)
  rw [he,Int.cast_mul,Int.cast_pow]
  have hr := rate_ne h b j
  have hu := unit_pos
  field_simp
  exact le_rfl

theorem tail_ge (h : Valid g) (b : Bool) (j : ℕ) (hj : g.J < j) :
    1 / rate g b j ≤ gamma g b := by
  cases b
  · apply le_trans _ (rounded_ge h false (g.J+1))
    apply one_div_le_one_div_of_le (rate_pos h _ _ (.inr (by omega)))
    simp only [rate,sign,Bool.false_eq_true,ite_false,Int.cast_one,one_mul]
    exact sub_le_sub_left (pow_le_pow_of_le_one (upos h).le (ult h).le (by omega)) _
  · have hh : lambda ≤ rate g true j := by
      simp only [rate,sign,ite_true,Int.cast_neg,Int.cast_one,neg_one_mul,sub_neg_eq_add]
      exact le_add_of_nonneg_right (pow_pos (upos h) _).le
    apply (one_div_le_one_div_of_le lambda_pos hh).trans
    apply (le_div_iff₀ unit_pos).mpr
    apply le_trans _ (upward (unit^2) levelN (by norm_num [levelN]))
    norm_num [lambda,levelN,unit]

end Mediation.ArcPoly
