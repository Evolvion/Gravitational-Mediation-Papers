import Mediation.HeraldContinuous
import Mediation.HeraldShape

/-! Appendix D, second stage, before optimizing the control. The
coordinates (s,t) are recovered from the exact normalized twirl.
The formulas apply to every transverse imaginary coordinate q. -/

noncomputable section
namespace Mediation.Herald
open Mediation.Spin Mediation.Limits Filter Set Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 3500

def axial (v : Plane) : Plane :=
  (-(v.1+(1-v.1)*((1+v.2)/3)),-(v.1+(1-v.1)*((1-2*v.2)/3)))

def score (p : Plane) := -(2*p.1+p.2+1)/2
def angle (p : Plane) := (1+3*(p.2+score p)/(1-score p))/2
def decode (p : Plane) : Plane := (score p,angle p)
def nextTwo (x u : Axis) (v : Plane) (d : ℝ) := decode (turn x u (axial v) d)

def speedTwo (s t q e : ℝ) :=
  (1-s^2)*(t*q-span t*q^2-2*((1+t)/3)*q^2*e^2)

def speedT (t q e : ℝ) :=
  3/2*(-t-span t*q+(1+4*t)/3*q*(t-span t*q) +
    4*((1+t)/3)*((1-2*t)/3)*q^2*e^2)

theorem score_axial (s t : ℝ) : score (axial (s,t)) = s := by
  simp [score,axial]
  ring

theorem decode_axial {s : ℝ} (t : ℝ) (hs : s < 1) : decode (axial (s,t)) = (s,t) := by
  have p := sub_pos.mpr hs
  rw [decode,angle,score_axial]
  simp only [axial,Prod.mk.injEq,true_and]
  field_simp
  ring

theorem axial_decode {p : Plane} (hs : score p < 1) : axial (decode p) = p := by
  have u := sub_pos.mpr hs
  apply Prod.ext <;> simp only [axial,decode,angle] <;> field_simp <;> unfold score <;> ring

theorem axial_cont : Continuous axial := by unfold axial; fun_prop

theorem decode_cont {p : Plane} (hs : score p < 1) : ContinuousAt decode p := by
  have h := (sub_pos.mpr hs).ne'
  unfold decode angle
  apply ContinuousAt.prodMk
  · unfold score; fun_prop
  · have c : Continuous score := by unfold score; fun_prop
    exact (continuousAt_const.add
      (((continuousAt_snd.add c.continuousAt).const_mul 3).div
        (continuousAt_const.sub c.continuousAt) h)).div_const _

theorem nextTwo_zero (x u : Axis) {s : ℝ} (t : ℝ) (hs : s < 1) :
    nextTwo x u (s,t) 0 = (s,t) := by rw [nextTwo,(at_zero x u _).2,decode_axial t hs]

theorem speed_eq (s t q : ℝ) {e : ℝ} (he : 0 < e) :
    let V := instantaneous (X 1 e) (U 1 q e) (axial (s,t))
    (-(2*((V 1+V 2)/2)+V 3)/2) = speedTwo s t q e := by
  simp [instantaneous,X,U,axial,rate,frame,K,L,Fin.sum_univ_succ,speedTwo,span]
  field_simp
  ring

theorem angle_eq (s t q : ℝ) {e : ℝ} (he : 0 < e) :
    let V := instantaneous (X 1 e) (U 1 q e) (axial (s,t))
    (1-(1-2*t)/3)*speedTwo s t q e + V 3 = 2*(1-s)*speedT t q e/3 := by
  simp [instantaneous,X,U,axial,rate,frame,K,L,Fin.sum_univ_succ,speedTwo,speedT,span]
  field_simp
  ring

theorem second_derivative {s e : ℝ} (t q : ℝ) (hs : s < 1) (he : 0 < e) :
    let V := nextTwo (X 1 e) (U 1 q e) (s,t)
    HasDerivAt (fun d => (V d).1) (speedTwo s t q e) 0 ∧
    HasDerivAt (fun d => (V d).2) (speedT t q e) 0 := by
  let x := X 1 e
  let u := U 1 q e
  let p := axial (s,t)
  let f := turn x u p
  let v := instantaneous x u p
  have z : f 0 = p := (at_zero x u p).2
  obtain ⟨d1,d2⟩ := turn_deriv x u p
  have a : HasDerivAt (fun d => score (f d)) (speedTwo s t q e) 0 := by
    have d := ((((d1.const_mul 2).add d2).add_const 1).neg).div_const 2
    rw [← speed_eq s t q he]
    exact d
  refine ⟨a,?_⟩
  have dp := sub_pos.mpr hs
  have sp : score p=s := score_axial s t
  have h : 1-score (f 0) ≠ 0 := by rw [z,sp]; exact dp.ne'
  have d2' : HasDerivAt (fun d => (f d).2) (v 3) 0 := d2
  have b := (((((d2'.add a).const_mul 3).div (a.const_sub 1) h).const_add 1).div_const 2)
  convert b using 1
  · rfl
  · simp only [Pi.add_apply, z, sp]
    have eq : (1-(1-2*t)/3)*speedTwo s t q e + v 3 = 2*(1-s)*speedT t q e/3 :=
      angle_eq s t q he
    have t3 : p.2 = -(s+(1-s)*((1-2*t)/3)) := rfl
    rw [t3]
    field_simp
    linear_combination -3*(1-s)*eq

end Mediation.Herald
