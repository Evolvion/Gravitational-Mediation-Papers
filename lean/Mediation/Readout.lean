import Mediation.Decision

/-! Convex projection onto the clipped disk and the scalar trial bounds for
a trusted one-bit feed-forward readout. Norms of the physical channel,
the code-space argument, and laboratory error budgets are external. -/
noncomputable section
namespace Mediation.Decision
set_option maxHeartbeats 1400000

def shift (x y b : ℝ) := (x+y-b)/2

theorem chord_projection {x y b : ℝ} (hb : 1 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : x^2+y^2 ≤ 1) (hout : b ≤ x+y) :
    0 ≤ x-shift x y b ∧ 0 ≤ y-shift x y b ∧
    (x-shift x y b)^2+(y-shift x y b)^2 ≤ 1 ∧
    x-shift x y b+(y-shift x y b)=b ∧
    ∀ a c : ℝ, a+c ≤ b → 2*shift x y b^2 ≤ (x-a)^2+(y-c)^2 := by
  have hx' : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hy' : y ≤ 1 := by nlinarith [sq_nonneg x]
  unfold shift
  refine ⟨by linarith,by linarith,?_,by ring,?_⟩
  · linarith only [hu, pow_le_pow_left₀ (by linarith : 0 ≤ b) hout 2]
  · intro a c h
    have q : x+y-b ≤ x+y-a-c := by linarith
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hout) q 2,sq_nonneg (x-a-(y-c))]

theorem chord_mixture {u v c s : ℝ} (hcs : s<c) (h1 : c^2+s^2=1)
    (hw : u^2+v^2 ≤ 1) (h : u+v=c+s) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ u=a*c+(1-a)*s ∧ v=a*s+(1-a)*c := by
  have he : (u-s)*(u-c) ≤ 0 := by
    linarith only [hw,h1,congrArg (fun z : ℝ => z*(v+c+s-u)) h]
  have hl : s ≤ u := by
    by_contra! h'
    exact (not_lt.mpr he) (mul_pos_of_neg_of_neg (sub_neg.mpr h')
      (sub_neg.mpr (h'.trans hcs)))
  have ht : u ≤ c := by
    by_contra! h'
    exact (not_lt.mpr he) (mul_pos (sub_pos.mpr (hcs.trans h')) (sub_pos.mpr h'))
  have hd := sub_pos.mpr hcs
  refine ⟨(u-s)/(c-s),div_nonneg (sub_nonneg.mpr hl) hd.le,
    (div_le_one hd).mpr (by linarith),?_,?_⟩
  · field_simp
    ring
  · field_simp
    linear_combination (c-s)*h

/-- The factor on the first sign affects only the conditional Y term. -/
theorem conditional_sign (R x y : ℝ) :
    R*((1+R)/2*(x-y)+(1-R)/2*(x+y))=R*x-R^2*y := by ring

def adaptive (m y : ℝ) :=
  (125/143)*(1/2+m*Real.sqrt 2/4)+(18/143)*(1-y)

theorem root_two_bracket : 1.414213 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 1.414214 := by
  constructor
  · exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_le_iff).mpr (by norm_num)

theorem adaptive_null (m y : ℝ) (hy : 0 ≤ y)
    (h : m ≤ 1.015+0.405*(y+0.005)) : adaptive m y < 0.877249 := by
  have hl : 0 ≤ 1.015+0.405*(y+0.005) := by positivity
  have h1 := mul_le_mul h root_two_bracket.2 (Real.sqrt_nonneg 2) hl
  unfold adaptive
  linarith only [hy,h1]

theorem adaptive_after_wait (m : ℝ)
    (h : 1.07113 * 0.9999 - 0.005 - 2*Real.sqrt 2 * 0.001 ≤ m) : 1.06319 ≤ m := by
  linarith only [h,root_two_bracket.2]

theorem adaptive_power (m y : ℝ) (hy : y ≤ 0.015)
    (hs : 1.06319 ≤ m) : 0.889627 < adaptive m y := by
  have h1 := mul_le_mul hs root_two_bracket.1 (by norm_num) (by linarith)
  unfold adaptive
  linarith only [hy,h1]

end Mediation.Decision
