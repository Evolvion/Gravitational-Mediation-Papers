import Mediation.ArcCover
import Mediation.ArcMass22Low
import Mediation.ArcMass22High
import Mediation.ArcMass23Low
import Mediation.ArcMass23High
import Mediation.ArcMoment22Low
import Mediation.ArcMoment22High
import Mediation.ArcMoment23Low
import Mediation.ArcMoment23High

/-! Eight exact polynomial checks give the four upper endpoints
of the rigid-orientation table in Paper I. -/

noncomputable section
namespace Mediation.ArcPoly
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

open Mediation.Distance

theorem mass22_joint : Joint Mass22Low.grid Mass22High.grid := by
  refine ⟨?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,Mass22Low.verified,Mass22High.verified⟩
  · constructor <;> norm_num [lambda,levelN,unit,u,Mass22Low.grid]
  · constructor <;> norm_num [lambda,levelN,unit,u,Mass22High.grid]

theorem mass22_upper : k22 1 2.025836 < level :=
  upper_endpoint mass22_joint (s := 2.025836) (by norm_num [distance,u,Mass22Low.grid])

theorem mass23_joint : Joint Mass23Low.grid Mass23High.grid := by
  refine ⟨?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,Mass23Low.verified,Mass23High.verified⟩
  · constructor <;> norm_num [lambda,levelN,unit,u,Mass23Low.grid]
  · constructor <;> norm_num [lambda,levelN,unit,u,Mass23High.grid]

theorem mass23_upper : k23 1 2.029960 < level :=
  upper_endpoint mass23_joint (s := 2.029960) (by norm_num [distance,u,Mass23Low.grid])

theorem moment22_joint : Joint Moment22Low.grid Moment22High.grid := by
  refine ⟨?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,Moment22Low.verified,Moment22High.verified⟩
  · constructor <;> norm_num [lambda,levelN,unit,u,Moment22Low.grid]
  · constructor <;> norm_num [lambda,levelN,unit,u,Moment22High.grid]

theorem moment22_upper : k22 2 2.020200 < level :=
  upper_endpoint moment22_joint (s := 2.020200) (by norm_num [distance,u,Moment22Low.grid])

theorem moment23_joint : Joint Moment23Low.grid Moment23High.grid := by
  refine ⟨?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,Moment23Low.verified,Moment23High.verified⟩
  · constructor <;> norm_num [lambda,levelN,unit,u,Moment23Low.grid]
  · constructor <;> norm_num [lambda,levelN,unit,u,Moment23High.grid]

theorem moment23_upper : k23 2 2.022344 < level :=
  upper_endpoint moment23_joint (s := 2.022344) (by norm_num [distance,u,Moment23Low.grid])

end Mediation.ArcPoly
