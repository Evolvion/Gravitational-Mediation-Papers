import Mediation.OffsetInteger

/-! Exact Horner evaluation reads the coefficient list in increasing
order with the positive phase. Its modulus matches the negative-phase
polynomial. The error recursion absorbs all amplification provided
eight times the number of coefficients is at most the scale. -/

noncomputable section
namespace Mediation.Planes.Offset
set_option maxHeartbeats 2600000

def exactFold (v : List ℤ) (y : ℝ) (z : ℂ) :=
  v.foldl (fun w a => w * unit y + a) z

theorem unit_cancel (y : ℝ) : unit y * unit (-y) = 1 := by
  rw [← unit_add,add_neg_cancel]
  simp [unit,axis]

theorem exactFold_eq (v : List ℤ) (y : ℝ) (z : ℂ) :
    unit y * exactFold v y z = unit y ^ v.length * (unit y * z + series v (unit (-y))) := by
  induction v generalizing z with
  | nil => simp [exactFold,series_nil]
  | cons a t ih =>
    rw [show exactFold (a::t) y z = exactFold t y (z*unit y+a) by rfl,ih,
      List.length_cons,pow_succ,series_cons]
    linear_combination -(unit y ^ t.length) * series t (unit (-y)) * unit_cancel y

theorem exactFold_norm (v : List ℤ) (y : ℝ) :
    ‖exactFold v y 0‖ = ‖series v (unit (-y))‖ := by
  have he := congrArg norm (exactFold_eq v y 0)
  rw [norm_mul,unit_norm,one_mul,mul_zero,zero_add,norm_mul,norm_pow,unit_norm,
    one_pow,one_mul] at he
  exact he

variable {Q : ℕ} {y : ℚ}

theorem update_error (hQ : Q ≤ 10^24) (hp : 0 < Q) (hl : 0 ≤ y) (hu : y ≤ 2)
    (z : ℤ × ℤ) (w : ℂ) (a : ℤ) :
    ‖coord (step Q (phase Q y) z a) - (w*unit y + a)‖ ≤
      2 + (‖coord z - w‖ * (1+4/(Q:ℝ)) + ‖w‖ * (4/(Q:ℝ))) := by
  let u := coord (phase Q y) / Q
  apply (norm_sub_le_norm_sub_add_norm_sub _ (coord z * u + a) _).trans
  refine add_le_add (step_error hp _ _ _) ?_
  rw [add_sub_add_right_eq_sub,
    show coord z * u - w*unit y = (coord z - w) * u + w * (u - unit y) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (phase_norm hQ hp hl hu) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (phase_error hQ hp hl hu) (norm_nonneg _))

theorem error_step {m B e c M : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hl : 2*m*c ≤ 1) (hM : 2+M*c ≤ B) (he : e ≤ 2*m*B) :
    2 + (e*(1+c)+M*c) ≤ 2*(m+1)*B := by
  linarith only [mul_le_mul_of_nonneg_right hl hB,hM,
    mul_le_mul_of_nonneg_right he (add_nonneg zero_le_one hc)]

theorem horner_error (hQ : Q ≤ 10^24) (hp : 0 < Q) (hl : 0 ≤ y) (hu : y ≤ 2)
    (v : List ℤ) (hlen : 8*v.length ≤ Q) {B : ℝ}
    (hB : 2+(mass v:ℝ)*(4/(Q:ℝ)) ≤ B) :
    ‖coord (horner Q v y) - exactFold v y 0‖ ≤ 2*v.length*B := by
  induction v using List.reverseRecOn with
  | nil => simp [horner,coord,exactFold]
  | append_singleton v a ih =>
    have hm : (mass v:ℝ) ≤ (mass (v++[a]):ℝ) := by
      exact_mod_cast show mass v ≤ mass (v++[a]) by simp [mass,abs_nonneg]
    have hB' := (add_le_add_right (mul_le_mul_of_nonneg_right hm
      (by positivity : 0 ≤ 4/(Q:ℝ))) 2).trans hB
    rw [List.length_append,List.length_singleton] at hlen ⊢
    rw [Nat.cast_add,Nat.cast_one]
    have hvl : 8*v.length ≤ Q := by omega
    have hc : 2*(v.length:ℝ)*(4/(Q:ℝ)) ≤ 1 := by
      rw [← mul_div_assoc,div_le_one (by positivity : 0 < (Q:ℝ))]
      have h : (8:ℝ)*v.length ≤ Q := by exact_mod_cast hvl
      linarith only [h]
    have hb : 0 ≤ B := by
      have hh := mass_nonneg v
      exact le_trans (by positivity) hB'
    rw [show horner Q (v++[a]) y = step Q (phase Q y) (horner Q v y) a by
      simp [horner,List.foldl_append],
      show exactFold (v++[a]) y 0 = exactFold v y 0 * unit y + a by simp [exactFold]]
    apply (update_error hQ hp hl hu _ _ _).trans
    apply error_step hb (by positivity) hc _ (ih hvl hB')
    rw [exactFold_norm]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right
      (series_bound _ (unit_norm _)) (by positivity)) _).trans hB'

end Mediation.Planes.Offset
