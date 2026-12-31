import Mediation.GapCurve
import Mediation.Endpoints

/-! Strict, unique crossings for the actual infinite Pascal matrices.
The upper tests are run one hundredth of an attounit inside the printed
endpoints, in the same integer intervals. Strict decrease gives the rest. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

open Mediation.Distance Mediation.Series

def transition (p : ℕ) (b c : ℝ) :=
  2 < c ∧ kappa p c = b ∧ ∀ s, 2 < s →
    (b < kappa p s ↔ s < c) ∧ (kappa p s = b ↔ s = c) ∧ (kappa p s < b ↔ c < s)

theorem cross {p : ℕ} {a b d : ℝ} (ha : 2 < a) (hd : a < d)
    (hl : b < kappa p a) (hr : kappa p d < b) :
    ∃ c ∈ Set.Ioo a d, transition p b c := by
  obtain ⟨c,hc,he⟩ := intermediate_value_Ioo' hd.le
    ((continuous_gap p).mono (show Set.Icc a d ⊆ Set.Ioi 2 from
      fun _ h => ha.trans_le h.1)) (show b ∈ Set.Ioo _ _ from ⟨hr,hl⟩)
  have hc' : c ∈ Set.Ioi (2:ℝ) := ha.trans hc.1
  refine ⟨c,hc,hc',he,?_⟩
  intro s hs
  rw [← he]
  exact ⟨(decreasing p).lt_iff_gt hc' hs,
    ⟨fun h => (decreasing p).injOn hs hc' h, fun h => by rw [h]⟩,
    (decreasing p).lt_iff_gt hs hc'⟩

theorem upper_root {s : ℝ} (h : 2.025 ≤ s) : root s ≤ 0.86 := by
  have hc : s-2*0.86 ≤ Real.sqrt (s^2-4) := Real.le_sqrt_of_sq_le (by nlinarith)
  unfold root
  linarith

theorem strict_upper {t s : ℝ} (ht : 2.025 ≤ t) (h : t < s) {extra : Bool}
    (hu : safe (root t) extra) : kappa (deletes extra) s < level := by
  have h2 : 2 < t := by linarith
  exact ((decreasing _) h2 (h2.trans h) h).trans_le ((safe_constant h2 (upper_root ht) _).mpr hu)

theorem strict_lower {s : ℝ} (hs : 2.025 ≤ s) {extra : Bool}
    (hl : ¬ safe (root s) extra) : level < kappa (deletes extra) s :=
  lt_of_not_ge (fun h => hl ((safe_constant (by linarith) (upper_root hs) _).mp h))

theorem fixed_mass_endpoints :
    level < kappa 1 2.035824329861 ∧ kappa 1 2.035824329862 < level := by
  refine ⟨strict_lower (by norm_num) mass_lower, ?_⟩
  apply strict_upper (t := 2.03582432986199999999) (extra := false) (by norm_num) (by norm_num)
  apply mass_box
  have h : de 827793319167316314 ≤ root 2.03582432986199999999 ∧
      root 2.03582432986199999999 ≤ de 827793319167316315 := by
    apply bracket <;> norm_num [de, Q]
  exact ⟨by norm_num [de,Q], h.1, h.2, by norm_num [de,Q]⟩

theorem fixed_moment_endpoints :
    level < kappa 2 2.025418034295 ∧ kappa 2 2.025418034296 < level := by
  refine ⟨strict_lower (by norm_num) moment_lower, ?_⟩
  apply strict_upper (t := 2.02541803429599999999) (extra := true) (by norm_num) (by norm_num)
  apply moment_box
  have h : de 852772925496152517 ≤ root 2.02541803429599999999 ∧
      root 2.02541803429599999999 ≤ de 852772925496152518 := by
    apply bracket <;> norm_num [de,Q]
  exact ⟨by norm_num [de,Q], h.1, h.2, by norm_num [de,Q]⟩

/-- Fixed mass. Both open inequalities, uniqueness and the side of
the transition for every separation strictly greater than two. -/
theorem mass_critical :
    ∃ c ∈ Set.Ioo 2.035824329861 2.035824329862, transition 1 level c :=
  cross (by norm_num) (by norm_num) fixed_mass_endpoints.1 fixed_mass_endpoints.2

/-- Fixed mass and first moment. -/
theorem moment_critical :
    ∃ c ∈ Set.Ioo 2.025418034295 2.025418034296, transition 2 level c :=
  cross (by norm_num) (by norm_num) fixed_moment_endpoints.1 fixed_moment_endpoints.2

end Mediation.Harmonic
