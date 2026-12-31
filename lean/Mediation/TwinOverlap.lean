import Mediation.TwinRates

/-! Classical fidelity of the two displaced posteriors. The same
calculation covers zero prior weights, so a branch never needs to be
discarded before the extension is built. -/

noncomputable section
namespace Mediation.Twin
open Real
set_option maxHeartbeats 3200000


def F (X Y : ℝ) := √((1-X)*Y) + √(X*(1-Y))
def denom (c : Bool) (a b : ℝ) := if c then max a b else a+b

theorem denom_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c : Bool) :
    a ≤ denom c a b ∧ b ≤ denom c a b := by
  cases c
  · exact ⟨le_add_of_nonneg_right hb,le_add_of_nonneg_left ha⟩
  · exact ⟨le_max_left _ _,le_max_right _ _⟩

theorem denom_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < a+b) (c : Bool) :
    0 < denom c a b := by linarith only [denom_ge ha hb c,hh]

theorem fidelity {X Y : ℝ} (hx : 0≤X) (hy : 0≤Y) (hx' : X≤1) (hy' : Y≤1) :
    F X Y ^ 2 + (√((1-X)*(1-Y))-√(X*Y))^2 = 1 ∧
       √((1-X)*(1-Y))+√(X*Y) ≤ 1 := by
  have ha := sub_nonneg.mpr hx'
  have hb := sub_nonneg.mpr hy'
  have sq : (√((1-X)*(1-Y)))^2 = (1-X)*(1-Y) := sq_sqrt (mul_nonneg ha hb)
  have st : (√(X*Y))^2 = X*Y := sq_sqrt (mul_nonneg hx hy)
  have sa := sq_sqrt (mul_nonneg ha hy)
  have sb := sq_sqrt (mul_nonneg hx hb)
  have e : √((1-X)*Y)*√(X*(1-Y)) = √((1-X)*(1-Y))*√(X*Y) := by
    rw [← sqrt_mul (mul_nonneg ha hy),← sqrt_mul (mul_nonneg ha hb)]
    congr 1; ring
  constructor
  · unfold F
    linarith only [sq,st,sa,sb,e]
  · nlinarith only [sq,st,sa,sb,e,sq_nonneg (√((1-X)*Y)-√(X*(1-Y))),
      sq_nonneg (√((1-X)*(1-Y))+√(X*Y)-1)]

theorem regular_fidelity {X Y z V : ℝ} (hx : 0≤X) (hy : 0≤Y) (hx' : X≤1) (hy' : Y≤1)
    (hz : 0≤z) (hz' : z≤1) (hv : V^2*(1+z)^2 ≤ 4*z)
    (he : X*Y = z^2*((1-X)*(1-Y))) : V ≤ F X Y := by
  let L := √((1-X)*(1-Y))
  obtain ⟨hf,hu⟩ := fidelity hx hy hx' hy'
  have he' : √(X*Y) = z*L := by
    rw [he,sqrt_mul (sq_nonneg _),sqrt_sq hz]
  rw [he'] at hf hu
  have hl : 0 ≤ L := sqrt_nonneg _
  have hs : (L-z*L)^2 * (1+z)^2 ≤ (1-z)^2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg (by nlinarith only [mul_le_mul_of_nonneg_right hz' hl])
      (by positivity))
    linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hz')]
  apply le_of_sq_le_sq _ (by unfold F; positivity)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (1+z)^2)
  linarith only [hs,hv,congrArg (fun w : ℝ => w*(1+z)^2) hf]

theorem capped_fidelity {X Y z V : ℝ} (hx : 0≤X) (hy : 0≤Y) (hx' : X≤1) (hy' : Y≤1)
    (hz : 0≤z) (hz' : z≤1/3) (hv : V^2 ≤ 4*z*(1-z))
    (hxy : X*Y ≤ z^2) (he : X*Y=z^2 ∨ X=1 ∨ Y=1) : V ≤ F X Y := by
  obtain ⟨hf,hu⟩ := fidelity hx hy hx' hy'
  have h₁ : √(X*Y) ≤ z := (sqrt_le_iff).mpr ⟨hz,hxy⟩
  have hb : |√((1-X)*(1-Y))-√(X*Y)| ≤ 1-2*z := by
    apply abs_le.mpr
    constructor
    · linarith only [sqrt_nonneg ((1-X)*(1-Y)),h₁,hz']
    · rcases he with e|e|e
      · rw [e,sqrt_sq hz] at hu ⊢
        linarith only [hu]
      · rw [e,sub_self,zero_mul,sqrt_zero]
        linarith only [sqrt_nonneg (1*Y),hz']
      · rw [e,sub_self,mul_zero,sqrt_zero]
        linarith only [sqrt_nonneg (X*1),hz']
  have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hs
  apply le_of_sq_le_sq _ (by unfold F; positivity)
  linarith only [hv,hs,hf]

theorem coupling {a b l r z V : ℝ} {c : Bool} (ha : 0≤a) (hb : 0≤b) (hl : 0≤l)
    (hr : 0≤r) (hp : 0 < a+b) (hq : 0 < l+r) (hz : 0≤z) (hz' : z≤1)
    (he : b*l = z^2*(a*r)) (hv : Accept c z V) :
    V ≤ F (b/denom c a b) (l/denom c l r) := by
  have h₁ := denom_pos ha hb hp c
  have h₂ := denom_pos hl hr hq c
  have hx := div_nonneg hb h₁.le
  have hy := div_nonneg hl h₂.le
  have hx' := (div_le_one h₁).mpr (denom_ge ha hb c).2
  have hy' := (div_le_one h₂).mpr (denom_ge hl hr c).1
  cases c
  · apply regular_fidelity hx hy hx' hy' hz hz' hv
    change b/(a+b)*(l/(l+r)) = z^2*((1-b/(a+b))*(1-l/(l+r)))
    field_simp
    linarith only [he]
  · apply capped_fidelity hx hy hx' hy' hz hv.1 hv.2
    · rw [div_mul_div_comm,div_le_iff₀ (mul_pos h₁ h₂),he]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (denom_ge ha hb true).1 (denom_ge hl hr true).2 hr h₁.le) (sq_nonneg _)
    · rcases le_total a b with hab|hab
      · exact Or.inr (Or.inl (div_eq_one_iff_eq h₁.ne' |>.mpr (max_eq_right hab).symm))
      rcases le_total r l with hrl|hrl
      · exact Or.inr (Or.inr (div_eq_one_iff_eq h₂.ne' |>.mpr (max_eq_left hrl).symm))
      · left
        rw [div_mul_div_comm,div_eq_iff (mul_pos h₁ h₂).ne']
        simpa only [denom,ite_true,max_eq_left hab,max_eq_right hrl] using he

end Mediation.Twin
