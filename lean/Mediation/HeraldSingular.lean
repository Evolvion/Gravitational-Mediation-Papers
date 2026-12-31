import Mediation.HeraldCeiling

/-! Appendix D, singular histories. A quantitative form is useful:
the excess over the rank-three value is bounded linearly by the
unnormalized determinant, with no division by a success probability. -/

noncomputable section
namespace Mediation.Herald
open Real Set Mediation.Limits
set_option maxHeartbeats 2600000

theorem critical_identity : 4*critical*s3^2 = (1-s3)^2 := by
  have p : 0 < s3 := by linarith only [rank_three]
  unfold critical ratio
  field_simp
  ring

/-- An excess requires a smallest triplet coordinate of comparable size. -/
theorem smallest_mass {s x y z : ℝ} (hi : s3 ≤ s) (hz : 0 ≤ z)
    (sum : x+y+z=1-s) (h : critical*s^2 ≤ pair x y z) :
    s-s3 ≤ s3*z := by
  have s0 : 0 < s3 := by linarith only [rank_three]
  have sp : 0 < 1-s3 := by linarith only [rank_three]
  have cp : 0 ≤ 4*critical-1 := by linarith only [critical_bounds]
  have k : (4*critical-1)*s^2+2*s-1 ≤ 2*(1-s3)*z := by
    unfold pair at h
    have e : 4*(x*y+x*z+y*z)-(1-s)^2 = 2*(1-s)*z-3*z^2-(x-y)^2 := by
      rw [← sum]
      ring
    linarith only [e,h,sq_nonneg (x-y),sq_nonneg z,mul_le_mul_of_nonneg_right hi hz]
  have p : s3*((4*critical-1)*s^2+2*s-1) =
      s3*(4*critical-1)*(s-s3)^2 + 2*(1-s3)*(s-s3) := by
    linear_combination (2*s-s3)*critical_identity
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 2) sp)
  linarith only [p,mul_le_mul_of_nonneg_left k s0.le,
    mul_nonneg (mul_nonneg s0.le cp) (sq_nonneg (s-s3))]

def rankFactor := critical*s3*(1+s3)*(s3/s4)^4

theorem rankFactor_pos : 0 < rankFactor := by
  have cp : 0 < critical := by linarith only [critical_bounds]
  have s0 : 0 < s3 := by linarith only [rank_three]
  have t0 : 0 < s4 := by linarith only [rank_four]
  unfold rankFactor
  positivity

/-- Normal-form trace f, homogeneous concurrence C=fs and determinant
Δ=f⁴(1+s)xyz/16. The inequality is stable under every joint limit. -/
theorem determinant_bound {s x y z f : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 1) (hz : 0 ≤ z)
    (zy : z ≤ y) (yx : y ≤ x) (sum : x+y+z=1-s) (h : History s (pair x y z)) :
    rankFactor*(f*s-s3) ≤ 48*(f^4*(1+s)*x*y*z/16) := by
  obtain ⟨e,_,sp,su⟩ := history_upper h
  have yp := hz.trans zy
  have xp := yp.trans yx
  rcases le_total (f*s) s3 with lo|hi
  · exact (mul_nonpos_of_nonneg_of_nonpos rankFactor_pos.le (sub_nonpos.mpr lo)).trans
      (by positivity)
  have fs : f*s ≤ s := mul_le_of_le_one_left sp hf'
  have ss := hi.trans fs
  have p : 0 < s3 := by linarith only [rank_three]
  have q : 0 < s4 := by linarith only [rank_four]
  have cp : 0 < critical := by linarith only [critical_bounds]
  have h1 := (show f*s-s3 ≤ s-s3 by linarith only [fs]).trans (smallest_mass ss hz sum e)
  have h2 : critical*s3^2 ≤ 3*x*y := by
    unfold pair at e
    linarith only [e,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le ss 2) cp.le,
      mul_le_mul_of_nonneg_left zy xp,mul_le_mul_of_nonneg_left (zy.trans yx) yp]
  have h3 : s3/s4 ≤ f := (div_le_iff₀ q).mpr
    (hi.trans (mul_le_mul_of_nonneg_left su hf))
  have h4 : (s3/s4)^4*(1+s3) ≤ f^4*(1+s) :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) h3 4) (by linarith only [ss])
      (by positivity) (by positivity)
  have h5 := mul_le_mul h2 h4 (by positivity) (by positivity)
  have h6 := mul_le_mul_of_nonneg_left h1 rankFactor_pos.le
  unfold rankFactor at h6 ⊢
  linarith only [h6,mul_le_mul_of_nonneg_right h5 hz]

/-- Observable triples (concurrence, negativity, determinant). The
normal-form identities and the pure-state convexity bound enter here. -/
inductive Branch : ℝ → ℝ → ℝ → Prop where
  | separable {d} (hd : 0 ≤ d) : Branch 0 0 d
  | filtered {s x y z f n} (hf : 0 ≤ f) (hf' : f ≤ 1) (hz : 0 ≤ z) (zy : z ≤ y)
      (yx : y ≤ x) (sum : x+y+z=1-s) (h : History s (pair x y z)) (hn : 2*n ≤ f*s) :
      Branch (f*s) n (f^4*(1+s)*x*y*z/16)

def branches : Set (ℝ × ℝ × ℝ) := {u | Branch u.1 u.2.1 u.2.2}

theorem branch_upper {c n d : ℝ} (h : Branch c n d) :
    2*n ≤ c ∧ c ≤ s4 ∧ rankFactor*(c-s3) ≤ 48*d := by
  cases h with
  | separable hd =>
    refine ⟨by norm_num,by linarith only [rank_four],?_⟩
    exact (mul_nonpos_of_nonneg_of_nonpos rankFactor_pos.le
      (by linarith only [rank_three])).trans (by linarith only [hd])
  | filtered hf hf' hz zy yx sum h hn =>
    have u := (history_upper h).2.2
    exact ⟨hn,(mul_le_of_le_one_left u.1 hf').trans u.2,
      determinant_bound hf hf' hz zy yx sum h⟩

theorem closure_upper {c n d : ℝ} (h : (c,n,d) ∈ closure branches) :
    2*n ≤ c ∧ c ≤ s4 ∧ rankFactor*(c-s3) ≤ 48*d := by
  let S : Set (ℝ × ℝ × ℝ) :=
    {u | 2*u.2.1 ≤ u.1} ∩ ({u | u.1 ≤ s4} ∩ {u | rankFactor*(u.1-s3) ≤ 48*u.2.2})
  have hs : IsClosed S := (isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
  exact closure_minimal (fun _ hx => branch_upper hx) hs h

theorem singular_upper {c n : ℝ} (h : (c,n,0) ∈ closure branches) :
    c ≤ s3 ∧ n ≤ s3/2 := by
  obtain ⟨l,_,u⟩ := closure_upper h
  have e : c ≤ s3 := sub_nonpos.mp (nonpos_of_mul_nonpos_right
    (show rankFactor*(c-s3) ≤ 0 by linarith only [u]) rankFactor_pos)
  exact ⟨e,by linarith only [l,e]⟩

end Mediation.Herald
