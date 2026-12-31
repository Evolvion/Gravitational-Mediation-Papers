import Mediation.ArcUpper
import Mediation.OrientationEndpoints

/-! All six entries in Table I of Paper I, at the harmonic-array level.
The strict brackets govern the full half-line of separations. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

open Mediation.Distance

theorem rigid_cross {p : ℕ} (hp : 0 < p) (b : Bool) {l r : ℝ} (hl : 2 < l) (hr : 2 < r)
    (a : level < correlation axes p true b l) (d : correlation axes p true b r < level) :
    ∃ c ∈ Set.Ioo l r, orientationTransition axes p true b level c := by
  obtain ⟨c,hc⟩ := tilt_threshold axes hp true b (v := level)
    (by unfold level; positivity)
    (by rw [level,Real.sqrt_lt (by norm_num) zero_le_one];norm_num)
  exact ⟨c,⟨(hc.2.2 _ hl).1.mp a,(hc.2.2 _ hr).2.2.mp d⟩,hc⟩

theorem mass22_critical :
    ∃ c ∈ Set.Ioo 2.025834 2.025836, orientationTransition axes 1 true true level c :=
  rigid_cross (by decide) _ (by norm_num) (by norm_num)
    Mediation.Rigid.mass22_lower Mediation.ArcPoly.mass22_upper

theorem mass23_critical :
    ∃ c ∈ Set.Ioo 2.029957 2.029960, orientationTransition axes 1 true false level c :=
  rigid_cross (by decide) _ (by norm_num) (by norm_num)
    Mediation.Rigid.mass23_lower Mediation.ArcPoly.mass23_upper

theorem moment22_critical :
    ∃ c ∈ Set.Ioo 2.020195 2.020200, orientationTransition axes 2 true true level c :=
  rigid_cross (by decide) _ (by norm_num) (by norm_num)
    Mediation.Rigid.moment22_lower Mediation.ArcPoly.moment22_upper

theorem moment23_critical :
    ∃ c ∈ Set.Ioo 2.022340 2.022344, orientationTransition axes 2 true false level c :=
  rigid_cross (by decide) _ (by norm_num) (by norm_num)
    Mediation.Rigid.moment23_lower Mediation.ArcPoly.moment23_upper

theorem three_percent :
    level < k23 1 2.0299 ∧ k23 1 2.03 < level ∧ level < k33 1 2.03 ∧
    k33 2 2.0299 < level ∧ k33 2 2.03 < level := by
  obtain ⟨x,⟨x₁,x₂⟩,hx⟩ := mass23_critical
  obtain ⟨y,⟨y₁,_⟩,hy⟩ := mass_critical
  obtain ⟨z,⟨_,z₂⟩,hz⟩ := moment_critical
  refine ⟨(hx.2.2 _ (by norm_num)).1.mpr (by linarith only [x₁]),
    (hx.2.2 _ (by norm_num)).2.2.mpr (by linarith only [x₂]),?_⟩
  unfold k33
  rw [free_pair _ _ (by norm_num : (2:ℝ) < 2.03),
    free_pair _ 2 (by norm_num : (2:ℝ) < 2.0299),free_pair _ 2 (by norm_num : (2:ℝ) < 2.03)]
  exact ⟨(hy.2.2 _ (by norm_num)).1.mpr (by linarith only [y₁]),
    (hz.2.2 _ (by norm_num)).2.2.mpr (by linarith only [z₂]),
    (hz.2.2 _ (by norm_num)).2.2.mpr (by linarith only [z₂])⟩

end Mediation.Harmonic
