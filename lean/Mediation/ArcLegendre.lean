import Mediation.ArcNorm

/-! Clear the projective denominator in every differentiated Legendre
polynomial. This includes the vanishing entries above the diagonal. -/

noncomputable section
namespace Mediation.ArcPoly
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

variable {g : Mesh} {y : ℝ}

theorem nat_models (y : ℝ) (n : ℕ) : Models y (C n) n := by
  simpa only [Int.cast_natCast] using constant y n

theorem zero_models (y : ℝ) : Models y (C 0) 0 := by simpa using constant y 0

theorem Models.change {p : Pack} {x x' : ℝ} (a : Models y p x) (h : x = x') : Models y p x' :=
  h ▸ a

theorem num_eq (g : Mesh) (hy : 0 ≤ y) : num g y = den y * cosine g y :=
  (mul_div_cancel₀ _ (den_pos hy).ne').symm

theorem leg_models (g : Mesh) (hy : 0 ≤ y) (l m : ℕ) :
    Models y (polyLeg g l m) (fac l * den y^(l-m) * leg l m (cosine g y)) := by
  induction l generalizing m with
  | zero =>
    cases m with
    | zero => simpa [polyLeg,leg,fac] using constant y 1
    | succ k => simpa [polyLeg,leg] using zero_models y
  | succ l ih =>
    cases m with
    | zero =>
      rw [polyLeg]
      apply ((((nat_models y (l+1)).mul (r_models g y)).mul (ih 0)).sub
        ((sine_models g hy).mul (ih 1))).change
      rw [leg,fac_succ,num_eq g hy,Nat.sub_zero,Nat.sub_zero]
      push_cast
      cases l with
      | zero => norm_num [leg];ring
      | succ l =>
        rw [Nat.add_sub_cancel]
        push_cast
        rw [pow_succ (den y) (l+1),pow_succ (den y) l]
        field_simp
    | succ m =>
      rw [polyLeg]
      apply ((nat_models y (l+1)).mul (((r_models g y).mul (ih (m+1))).add
        ((nat_models y (l+m+1)).mul (ih m)))).change
      rw [leg,fac_succ,num_eq g hy,Nat.succ_sub_succ_eq_sub]
      push_cast
      by_cases hl : l < m+1
      · rw [leg_tail _ _ _ hl];ring
      rw [show l-m = l-(m+1)+1 by omega,pow_succ]
      ring

theorem raw_models (g : Mesh) (hy : 0 ≤ y) (l m : ℕ) :
    Models y (if l < g.p then C l.factorial * raised t (l-m) else polyLeg g l m)
      (fac l * den y^(l-m) * P g y l m) := by
  rw [P]
  split
  · rw [mul_one]
    exact (nat_models y l.factorial).mul ((t_models y).pow _)
  exact leg_models _ hy _ _

end Mediation.ArcPoly
