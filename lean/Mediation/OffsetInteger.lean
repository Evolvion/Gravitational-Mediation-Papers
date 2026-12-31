import Mediation.OffsetPhase

/-! Arithmetic error of one signed integer Horner step and the final
integer upper bound on the Euclidean norm. -/

noncomputable section
namespace Mediation.Planes.Offset
set_option maxHeartbeats 2600000

variable {Q : ℕ}

theorem ediv_bound (hp : 0 < Q) (a : ℤ) :
    (↑(a / (Q:ℤ)):ℝ) ≤ (a:ℝ)/Q ∧ (a:ℝ)/Q ≤ (↑(a / (Q:ℤ)):ℝ) + 1 := by
  have h : (0:ℤ) < Q := by exact_mod_cast hp
  have h' : (0:ℝ) < Q := by exact_mod_cast hp
  rw [le_div_iff₀ h',div_le_iff₀ h']
  constructor
  · exact_mod_cast Int.ediv_mul_le a h.ne'
  · have hh : a ≤ (a / (Q:ℤ)+1)*Q := by
      rw [add_mul,one_mul,mul_comm]
      linarith only [Int.emod_lt_of_pos a h,Int.emod_add_mul_ediv a (Q:ℤ)]
    exact_mod_cast hh

theorem ediv_error (hp : 0 < Q) (a : ℤ) :
    ‖(↑(a / (Q:ℤ)):ℂ)-(a:ℂ)/Q‖ ≤ 1 := by
  have hh := ediv_bound hp a
  rw [show (↑(a / (Q:ℤ)):ℂ)-(a:ℂ)/Q = ((↑(a / (Q:ℤ))-(a:ℝ)/Q:ℝ):ℂ) by
    push_cast; rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hh.1)]
  linarith only [hh.2]

theorem coord_mul (u z : ℤ × ℤ) :
    coord z * coord u =
      ((z.1*u.1-z.2*u.2:ℤ):ℂ) + ((z.1*u.2+z.2*u.1:ℤ):ℂ)*Complex.I := by
  unfold coord
  push_cast
  linear_combination (z.2:ℂ) * (u.2:ℂ) * Complex.I_sq

theorem step_error (hp : 0 < Q) (u z : ℤ × ℤ) (v : ℤ) :
    ‖coord (step Q u z v) - (coord z * (coord u / Q) + v)‖ ≤ 2 := by
  let a := z.1*u.1-z.2*u.2
  let b := z.1*u.2+z.2*u.1
  let r := (a / (Q:ℤ),b / (Q:ℤ))
  have hr : coord (step Q u z v) = coord r + v := by
    unfold r a b coord step
    dsimp only
    rw [Int.cast_add,add_right_comm]
  rw [hr,add_sub_add_right_eq_sub,← mul_div_assoc,coord_mul,add_div,← div_mul_eq_mul_div]
  exact coord_error r _ _ (ediv_error hp a) (ediv_error hp b)

theorem modulus_bound (z : ℤ × ℤ) : ‖coord z‖ ≤ (modulus z:ℝ) := by
  let r := z.1^2+z.2^2
  have hr : 0 ≤ r := by unfold r; positivity
  have he : ‖coord z‖^2 = (r.toNat:ℝ) := by
    rw [Complex.sq_norm,Complex.normSq_apply,← Int.cast_natCast,Int.toNat_of_nonneg hr]
    simp [coord,r,sq]
  have h : r.toNat ≤ (r.toNat.sqrt + 1)^2 :=
    (Nat.sqrt_lt'.mp (Nat.lt_succ_self _)).le
  apply (sq_le_sq₀ (norm_nonneg _) (by unfold modulus; positivity)).mp
  rw [he,modulus]
  exact_mod_cast h

end Mediation.Planes.Offset
