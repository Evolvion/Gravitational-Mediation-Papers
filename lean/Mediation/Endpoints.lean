import Mediation.Distance

/-!
Numeral checks by kernel reduction. The endpoint numbers are constants,
not extra premises. "safe" names the constrained diagonal quadratic inequality.
-/
namespace Mediation.Distance
open Mediation.Series
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500

theorem mass_lower : ¬ safe (root 2.035824329861) false := by
  have h : rangeOK (root 2.035824329861) 827793319169493355 827793319169493356 := by
    have h1 : de 827793319169493355 ≤ root 2.035824329861 ∧ root 2.035824329861 ≤ de 827793319169493356 := by
      apply bracket <;> norm_num [de,Q]
    exact ⟨by norm_num [de,Q],h1.1,h1.2,by norm_num [de,Q]⟩
  have ha0 : subtotal 827793319169493355 lhi 0 144 = 8285928295991209270 := by decide +kernel
  exact first_unsafe h
    (by rw [bot, ha0]; norm_num [de,llo,lhi,Q])

theorem mass_box {u : ℝ} (h : rangeOK u 827793319167316314 827793319167316315) :
    safe u false := by
  have hb0 : subtotal 827793319167316315 llo 0 144 = 8285928295706196797 := by decide +kernel
  exact first_safe h
    (by rw [top, hb0]; norm_num [de,llo,lhi,Q])

theorem mass_upper : safe (root 2.035824329862) false := by
  have h : rangeOK (root 2.035824329862) 827793319167316314 827793319167316315 := by
    have h1 : de 827793319167316314 ≤ root 2.035824329862 ∧ root 2.035824329862 ≤ de 827793319167316315 := by
      apply bracket <;> norm_num [de,Q]
    exact ⟨by norm_num [de,Q],h1.1,h1.2,by norm_num [de,Q]⟩
  exact mass_box h

theorem moment_lower : ¬ safe (root 2.025418034295) true := by
  have h : rangeOK (root 2.025418034295) 852772925498818497 852772925498818498 := by
    have h1 : de 852772925498818497 ≤ root 2.025418034295 ∧ root 2.025418034295 ≤ de 852772925498818498 := by
      apply bracket <;> norm_num [de,Q]
    exact ⟨by norm_num [de,Q],h1.1,h1.2,by norm_num [de,Q]⟩
  have ha0 : subtotal 852772925498818497 lhi 0 144 = 13279571316550832349 := by decide +kernel
  have hb1 : subtotal 852772925498818498 llo 1 144 = 27123157773933711770 := by decide +kernel
  have ha2 : subtotal 852772925498818497 lhi 2 144 = 114686884356518928026 := by decide +kernel
  exact second_unsafe h
    (by rw [bot, ha2]; norm_num [de,llo,lhi,Q])
    (by rw [bot, ha0, top, hb1, bot, ha2]; norm_num [de,llo,lhi,Q])
    (by rw [bot, ha0, top, hb1, bot, ha2]; norm_num [de,llo,lhi,Q])

theorem moment_box {u : ℝ} (h : rangeOK u 852772925496152517 852772925496152518) :
    safe u true := by
  have hb0 : subtotal 852772925496152518 llo 0 144 = 13279571315727951588 := by decide +kernel
  have ha1 : subtotal 852772925496152517 lhi 1 144 = 27123157772394106813 := by decide +kernel
  have hb2 : subtotal 852772925496152518 llo 2 144 = 114686884349306889684 := by decide +kernel
  have ha2 : subtotal 852772925496152517 lhi 2 144 = 114686884349306886684 := by decide +kernel
  exact second_safe h
    (by rw [bot, ha2]; norm_num [de,llo,lhi,Q])
    (by rw [top, hb0, bot, ha1, top, hb2]; norm_num [de,llo,lhi,Q])
    (by rw [top, hb0, bot, ha1, top, hb2]; norm_num [de,llo,lhi,Q])

theorem moment_upper : safe (root 2.025418034296) true := by
  have h : rangeOK (root 2.025418034296) 852772925496152517 852772925496152518 := by
    have h1 : de 852772925496152517 ≤ root 2.025418034296 ∧ root 2.025418034296 ≤ de 852772925496152518 := by
      apply bracket <;> norm_num [de,Q]
    exact ⟨by norm_num [de,Q],h1.1,h1.2,by norm_num [de,Q]⟩
  exact moment_box h

end Mediation.Distance
