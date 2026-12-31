import Mediation.PlaneQuarter

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Universal threshold bound from the short symmetric extension
and continuous long-interaction Gram estimate. -/

open Mediation.Cell (density)
namespace Mixture
variable (m : Mixture)

theorem quarter {u : ℝ} (hh : 2.62 ≤ m.h) (hu : 1/4 ≤ u) :
    m.Accepts (exp (-u*m.h)) := by
  let v := exp (-u*m.h)^2
  have hp : 0 ≤ v := sq_nonneg _
  have hv : v ≤ 0.27 := m.quarter_upper hh hu
  have hj : 1.265*v ≤ m.J := m.quarter_lower hh hu
  have hd := m.quarter_D hh hv hj
  have hf : 0.46 ≤ 1-2*m.R*v := by
    linarith only [mul_le_mul m.R_le hv hp zero_le_one]
  have hi : v ≤ m.J := by linarith only [hp,hj]
  refine ⟨hi,(by linarith only [hf] : 0 ≤ 1-2*m.R*v),?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hi))
  change v*m.D^2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left hd hp,
    mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hj),hp,hj]

theorem quarter_capped {h d : ℝ} (hl : 5/3 ≤ h) (hr : h ≤ 2.62) (hd : h/4 ≤ d) :
    Accept true (exp (-h)) (exp (-d)) := by
  refine ⟨by linarith only [exp_53 hl],?_⟩
  have hh := mul_le_mul_of_nonneg_left (quarter_chord hl hr) (exp_pos (-h)).le
  rw [sq,← exp_add]
  apply le_trans (b:=exp (-h+0.5*h))
  · exact exp_le_exp.mpr (by linarith)
  rw [exp_add]
  linarith only [hh]

end Mixture

theorem raw_accept {C D : ℝ} (hc : 0<C) (r : Run) {mode : Bool}
    (h : Accept mode (exp (-scaleH r.loc C)) (exp (-decayD r.loc D))) :
    |score r C D| ≤ 2 := by
  rw [measured,matter_law]
  suffices hh : Tested (r.loc ∘ r.branch) r.Y C D (bell (r.A false) (r.A true)
      (r.B false) (r.B true)) r.input by
    simpa [Tested,r.norm] using hh
  apply pure_suffices r.sep
  intro x y hx _
  have hu := ray_pos x
  have hn : ray x ≠ 0 := by
    intro he
    rw [← ray_trace,he,trace_zero] at hx
    exact zero_ne_one hx
  let s : Model := ⟨r.loc,C,D,hc,weight r.branch (ray x),weight_nn _ hu,
    weight_pos _ hu hn,mode,h⟩
  exact model_bound s r.branch r.Y (r.ha _) (r.ha _) (r.hb _) (r.hb _) hu (ray_pos _) rfl

theorem raw_quarter {C D : ℝ} (hc : 1 ≤ C) (hu : 1/4 ≤ C*D) (r : Run) :
    |score r C D| ≤ 2 := by
  have hp := zero_lt_one.trans_le hc
  rcases le_total (scaleH r.loc C) (5/3) with hh|hh
  · exact short hp (by linarith only [hu]) r hh
  rcases le_total (scaleH r.loc C) 2.62 with hk|hk
  · apply raw_accept hp _ (mode:=true)
    rw [scale_decay hp]
    exact Mixture.quarter_capped hh hk (by
      linarith only [mul_le_mul_of_nonneg_right hu (scale_nonneg hp r.loc)])
  have hd : 0 ≤ D := nonneg_of_mul_nonneg_right (by linarith only [hu]) hp
  apply raw_det hc hd _ (by linarith only [hh])
  exact fun m he => m.quarter (by rw [he]; exact hk) hu

theorem upper_quarter {C : ℝ} (hc : 1 ≤ C) : uStar C ≤ 1/4 := by
  apply upper_reduction hc (by norm_num)
  exact fun r _ => raw_quarter hc (by rw [mul_div_cancel₀ _ (zero_lt_one.trans_le hc).ne']) r

end Mediation.Planes
