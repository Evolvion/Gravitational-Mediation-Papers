import Mediation.CellScore
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Paper II, continuous parameter cells. A lower supporting line for the
logarithm and an upper one for the damped mass, each with a quadratic
remainder. This route avoids differentiation under the integral sign. -/

noncomputable section
namespace Mediation.Cell
open Real Set
set_option maxHeartbeats 1000000

theorem support {z x y : ℝ} (f d : ℝ → ℝ)
    (df : ∀ t, z ≤ t → HasDerivAt f (d t) t)
    (mono : ∀ a b, z ≤ a → a ≤ b → d a ≤ d b)
    (hx : z ≤ x) (hy : z ≤ y) : f x + d x * (y-x) ≤ f y := by
  have chord {a b : ℝ} (ha : z ≤ a) (ab : a < b) :
      ∃ c ∈ Ioo a b, d c * (b-a) = f b - f a := by
    obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope f d ab
      (fun t ht => (df t (ha.trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => df t (ha.trans ht.1.le))
    exact ⟨c,hc,(eq_div_iff (sub_pos.mpr ab).ne').mp e⟩
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨c,hc,e⟩ := chord hx h
    linarith only [e,mul_le_mul_of_nonneg_right (mono x c hx hc.1.le) (sub_nonneg.mpr h.le)]
  · rw [h]; simp
  · obtain ⟨c,hc,e⟩ := chord hy h
    linarith only [e,mul_le_mul_of_nonneg_right (mono c x (hy.trans hc.1.le) hc.2.le)
      (sub_nonneg.mpr h.le)]

theorem log_lower {z x y : ℝ} (hz : 0 < z) (hx : z ≤ x) (hy : z ≤ y) :
    log x + x⁻¹ * (y-x) - (1/(2*z^2))*(y-x)^2 ≤ log y := by
  let c := 1/(2*z^2)
  have df (t : ℝ) (ht : z ≤ t) :
      HasDerivAt (fun v => log v + c*v^2) (t⁻¹+2*c*t) t := by
    convert (Real.hasDerivAt_log (hz.trans_le ht).ne').add
      ((hasDerivAt_pow 2 t).const_mul c) using 1
    norm_num
    ring
  have mono (a b : ℝ) (ha : z ≤ a) (ab : a ≤ b) :
      a⁻¹ + 2*c*a ≤ b⁻¹ + 2*c*b := by
    have pa := hz.trans_le ha
    have pb := pa.trans_le ab
    have p : z^2 ≤ a*b := by
      rw [sq]; exact mul_le_mul ha (ha.trans ab) hz.le pa.le
    dsimp [c]
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr p)]
  have l := support _ (fun t => t⁻¹+2*c*t) df mono hx hy
  dsimp [c] at l
  linarith only [l]

theorem square_le_exp {w : ℝ} (hw : 0 ≤ w) : w^2 ≤ exp w := by
  have l : w ≤ exp (w/2) := by
    calc
      w = 2 * (w/2-1+1) := by ring
      _ ≤ exp 1 * exp (w/2-1) := mul_le_mul
        (by linarith only [Real.add_one_le_exp 1]) (Real.add_one_le_exp _)
        (by linarith only [hw]) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  calc
    w^2 ≤ exp (w/2)^2 := pow_le_pow_left₀ hw l 2
    _ = exp w := by rw [sq,← exp_add,add_halves]

theorem mass_curvature {u z a : ℝ} (hu : 0 ≤ u) (hz : 0 < z) (ha : z ≤ a) :
    u^2 * exp (-u*a) ≤ 1/z^2 := by
  have p := mul_nonneg hu hz.le
  rw [le_div_iff₀ (by positivity),neg_mul,exp_neg]
  calc
    _ = (u*z)^2 / exp (u*a) := by ring
    _ ≤ 1 := (div_le_one (exp_pos _)).mpr ((square_le_exp p).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha hu)))

theorem mass_upper {u z x y : ℝ} (hu : 0 ≤ u) (hz : 0 < z) (hx : z ≤ x) (hy : z ≤ y) :
    exp (-u*y) ≤ exp (-u*x) - u * exp (-u*x) * (y-x) + (1/(2*z^2))*(y-x)^2 := by
  let c := 1/(2*z^2)
  have df (t : ℝ) (_ht : z ≤ t) :
      HasDerivAt (fun v => c*v^2 - exp (-u*v)) (2*c*t + u * exp (-u*t)) t := by
    convert ((hasDerivAt_pow 2 t).const_mul c).sub
      (((hasDerivAt_id' t).const_mul (-u)).exp) using 1
    norm_num
    ring
  have mono (a b : ℝ) (ha : z ≤ a) (ab : a ≤ b) :
      2*c*a + u * exp (-u*a) ≤ 2*c*b + u * exp (-u*b) := by
    have e : exp (-u*a) * (-u*(b-a)+1) ≤ exp (-u*b) := by
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (exp_pos _).le).trans_eq ?_
      rw [← exp_add]; congr 1; ring
    have l := mul_le_mul_of_nonneg_right (mass_curvature hu hz ha) (sub_nonneg.mpr ab)
    have r : 1/z^2 = 2*c := by dsimp [c]; ring
    rw [r] at l
    linarith only [l,mul_le_mul_of_nonneg_left e hu]
  have l := support _ (fun t => 2*c*t + u * exp (-u*t)) df mono hx hy
  dsimp [c] at l
  linarith only [l]

end Mediation.Cell
