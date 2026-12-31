import Mediation.Causal

noncomputable section
namespace Mediation.Remainder
set_option maxHeartbeats 1300000

theorem half_re (z : ℂ) (h : z.re ≤ 0) : (z/2).re ≤ 0 := by
  simp
  linarith

theorem norm_half (z : ℂ) : ‖z/2‖ = ‖z‖/2 := by simp

/-- An elementary dyadic refinement principle. -/
theorem refine_bound (F : ℂ → ℝ)
    (step : ∀ z : ℂ, z.re ≤ 0 → F z ≤ 2*F (z/2))
    (near : ∀ z : ℂ, ‖z‖ ≤ 1 → F z ≤ ‖z‖^2)
    (z : ℂ) (hz : z.re ≤ 0) : F z ≤ 0 := by
  have iter : ∀ (n : ℕ) (u : ℂ), u.re ≤ 0 →
      ∃ v : ℂ, F u ≤ (2:ℝ)^n*F v ∧ (2:ℝ)^n*‖v‖=‖u‖ := by
    intro n
    induction n with
    | zero => intro u _; exact ⟨u,by simp,by simp⟩
    | succ n ih =>
      intro u hu
      obtain ⟨v,hv,he⟩ := ih (u/2) (half_re _ hu)
      rw [norm_half] at he
      refine ⟨v,?_,?_⟩
      · rw [pow_succ]
        linarith only [hv,step u hu]
      · rw [pow_succ]
        linarith only [he]
  by_contra! h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max ‖z‖ (‖z‖^2/F z))
    (show (1:ℝ) < 2 by norm_num)
  obtain ⟨v,hv,he⟩ := iter n z hz
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hn
  have hp : 0 < (2:ℝ)^n := by positivity
  have hv' : ‖v‖ ≤ 1 := by apply le_of_mul_le_mul_left _ hp; linarith only [he,ha]
  have hw := (div_lt_iff₀ h).mp hb
  have hc := hv.trans (mul_le_mul_of_nonneg_left (near v hv') hp.le)
  linarith only [hw,congrArg (fun x : ℝ => x^2) he,mul_le_mul_of_nonneg_left hc hp.le]

theorem exp_linear {z : ℂ} (hz : z.re ≤ 0) : ‖Complex.exp z-1‖ ≤ ‖z‖ := by
  apply sub_nonpos.mp
  apply refine_bound (fun x => ‖Complex.exp x-1‖-‖x‖) _ _ z hz
  · intro x hx
    have hh : ‖Complex.exp (x/2)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      exact half_re _ hx
    have he : Complex.exp x-1 = (Complex.exp (x/2)+1)*(Complex.exp (x/2)-1) := by
      rw [show (Complex.exp (x/2)+1)*(Complex.exp (x/2)-1) =
            Complex.exp (x/2)*Complex.exp (x/2)-1 by ring,
        ← Complex.exp_add,show x/2+x/2=x by ring]
    have hp : ‖Complex.exp (x/2)+1‖ ≤ 2 :=
      (norm_add_le _ _).trans (by rw [norm_one]; linarith only [hh])
    rw [he,norm_mul,norm_half]
    linarith only [mul_le_mul_of_nonneg_right hp (norm_nonneg (Complex.exp (x/2)-1))]
  · intro x hx
    have hn := norm_add_le (Complex.exp x-1-x) x
    rw [sub_add_cancel] at hn
    linarith only [hn, Complex.norm_exp_sub_one_sub_id_le hx]

/-- Sharp half-plane Taylor constant, valid at arbitrary complex magnitude. -/
theorem exp_quadratic {z : ℂ} (hz : z.re ≤ 0) :
    ‖Complex.exp z-1-z‖ ≤ ‖z‖^2/2 := by
  apply sub_nonpos.mp
  apply refine_bound (fun x => ‖Complex.exp x-1-x‖-‖x‖^2/2) _ _ z hz
  · intro x hx
    have he : Complex.exp x-1-x =
        (Complex.exp (x/2)-1)^2+2*(Complex.exp (x/2)-1-x/2) := by
      conv_lhs => rw [show Complex.exp x = Complex.exp (x/2)*Complex.exp (x/2) by
        rw [← Complex.exp_add,show x/2+x/2=x by ring]]
      ring
    have hp := pow_le_pow_left₀ (norm_nonneg _) (exp_linear (half_re _ hx)) 2
    rw [norm_half] at hp
    have hn := norm_add_le ((Complex.exp (x/2)-1)^2) (2*(Complex.exp (x/2)-1-x/2))
    rw [← he,norm_pow,norm_mul] at hn
    norm_num at hn
    rw [norm_half]
    linarith only [hp,hn]
  · intro x hx
    linarith only [Complex.norm_exp_sub_one_sub_id_le hx, sq_nonneg ‖x‖]

end Mediation.Remainder
