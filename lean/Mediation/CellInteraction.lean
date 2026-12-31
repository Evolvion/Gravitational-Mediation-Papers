import Mediation.CellIntegral

/-! Uniform interaction interpolation for bounded measurable half-CHSH
responses. Both signs are controlled, with no smoothness requirement on
the spin settings. -/

noncomputable section
namespace Mediation.Cell
open MeasureTheory Real
set_option maxHeartbeats 1500000

structure Tests (L R E : ℝ → ℝ) (M : ℝ) : Prop where
  left : Test L M
  right : Test R M
  cross : Test E M

variable {L R E : ℝ → ℝ} {M z x y r s u a b : ℝ}

theorem Test.nonneg (h : Test L M) : 0 ≤ M := (abs_nonneg _).trans (h.bound 0)

theorem Tests.score_eq (w : Tests L R E M) (hx : 0 < x) (a b v : ℝ) :
    score L R E x a b v = a*expect (density x) L + b*expect (density x) R +
      2*√(a*b)*v*expect (density x) E := by
  let k := density x
  have i := density_int hx
  have j := (w.left.int i).const_mul a
  have l := (w.right.int i).const_mul b
  have m := (w.cross.int i).const_mul (2*√(a*b)*v)
  calc
    _ = ∫ t, (a*(k t*L t)+b*(k t*R t)) + 2*√(a*b)*v*(k t*E t) := by
      unfold score
      apply integral_congr_ae
      filter_upwards with t
      dsimp [k]
      ring
    _ = _ := by
      have jl : Integrable (fun t => a*(k t*L t)+b*(k t*R t)) := j.add l
      rw [integral_add jl m,integral_add j l,integral_const_mul,
        integral_const_mul,integral_const_mul]
      rfl

theorem expect_kernel (h u : ℝ) (f : ℝ → ℝ) :
    expect (kernel u h) f = exp (-u*h)*expect (density h) f := by
  unfold expect kernel
  simp only [mul_assoc,integral_const_mul]

theorem Tests.expanded (w : Tests L R E M) (hx : 0 < x) (a b u : ℝ) :
    score L R E x a b (exp (-u*x)) = a*expect (kernel 0 x) L + b*expect (kernel 0 x) R +
      2*√(a*b)*expect (kernel u x) E := by
  rw [w.score_eq hx,expect_kernel,expect_kernel,expect_kernel]
  simp only [neg_zero,zero_mul,exp_zero,one_mul,mul_assoc]

theorem Test.chord {D : ℝ} (f : Test L M) (hz : 0 < z) (hx : z ≤ x) (hy : x ≤ y)
    (bound : (∫ t, |kernel u x t - between u z y r s t|) ≤ D) :
    |expect (kernel u x) L - (r*expect (kernel u z) L + s*expect (kernel u y) L)| ≤ D*M := by
  have px := hz.trans_le hx
  have py := px.trans_le hy
  rw [← f.mix (kernel_int hz _) (kernel_int py _)]
  exact (f.difference (kernel_int px _) (between_int hz py _ _ _)).trans
    (mul_le_mul_of_nonneg_right bound f.nonneg)

theorem coherence_le (ha : 0 ≤ a) (hb : 0 ≤ b) (unit : a+b = 1) :
    2*√(a*b) ≤ 1 := by
  nlinarith only [Real.sq_sqrt (mul_nonneg ha hb),sq_nonneg (a-b),
    congrArg (fun t : ℝ => t^2) unit]

theorem triangle_three {A B C α β γ D H : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : 0 ≤ γ)
    (p : |A| ≤ D) (q : |B| ≤ D) (r : |C| ≤ H) :
    |α*A+β*B+γ*C| ≤ (α+β)*D+γ*H := by
  apply (abs_add_le _ _).trans
  rw [add_mul]
  refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_
  · rw [abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left p ha
  · rw [abs_mul,abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left q hb
  · rw [abs_mul,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left r hc

def interactionError (z y : ℝ) := 3/8*((y-z)/z)^2

theorem Tests.interaction (w : Tests L R E M) (hz : 0 < z) (hx : z ≤ x) (hy : x ≤ y)
    (h : Blend z x y r s) (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b) (unit : a+b = 1) :
    |score L R E x a b (exp (-u*x)) -
      (r*score L R E z a b (exp (-u*z))+s*score L R E y a b (exp (-u*y)))| ≤
      interactionError z y * M := by
  have px := hz.trans_le hx
  have py := px.trans_le hy
  have p := w.left.chord hz hx hy (h.diagonal hz hx hy)
  have q := w.right.chord hz hx hy (h.diagonal hz hx hy)
  have e := w.cross.chord hz hx hy (h.damped hz hx hy hu)
  have l := triangle_three ha hb (show 0 ≤ 2*√(a*b) by positivity) p q e
  rw [unit,one_mul] at l
  have c := mul_le_mul_of_nonneg_right (coherence_le ha hb unit)
    (mul_nonneg (variance_nonneg hx hy) w.left.nonneg)
  have d := mul_le_mul_of_nonneg_right (variance_max z x y) w.left.nonneg
  rw [w.expanded px,w.expanded hz,w.expanded py]
  apply le_trans _ (l.trans ?_)
  · apply le_of_eq
    congr 1
    ring
  unfold interactionError
  linarith only [c,d]

end Mediation.Cell
