import Mediation.TrialLower
import Mediation.TrialMass22
import Mediation.TrialMass23
import Mediation.TrialMoment22
import Mediation.TrialMoment23

/-! All four lower endpoints of the rigid-orientation table,
proved from finite trial amplitudes with exact full projections. -/

noncomputable section
namespace Mediation.Rigid
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

open Mediation.Distance
open Mass22 in
theorem mass22_lower :
    level < k22 1 2.025834 := by
  have hh : Valid g := by constructor <;> norm_num [g]
  have h := verified_lower hh _ _ (by intro; rfl) accepted
  have he : sep g = 2.025834 := by norm_num [sep,g]
  rw [he] at h
  exact h

open Moment22 in
theorem moment22_lower :
    level < k22 2 2.020195 := by
  have hh : Valid g := by constructor <;> norm_num [g]
  have h := verified_lower hh _ _ (by intro; rfl) accepted
  have he : sep g = 2.020195 := by norm_num [sep,g]
  rw [he] at h
  exact h

open Mass23 in
theorem mass23_lower :
    level < k23 1 2.029957 := by
  have hh : Valid g := by constructor <;> norm_num [g]
  have h := verified_lower hh _ _ (by simp) accepted
  have he : sep g = 2.029957 := by norm_num [sep,g]
  rw [he] at h
  exact h

open Moment23 in
theorem moment23_lower :
    level < k23 2 2.022340 := by
  have hh : Valid g := by constructor <;> norm_num [g]
  have h := verified_lower hh _ _ (by simp) accepted
  have he : sep g = 2.022340 := by norm_num [sep,g]
  rw [he] at h
  exact h

end Mediation.Rigid
