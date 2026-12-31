import Mediation.PlaneColumns

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Integrating the pointwise distance inequality at the actual
correlation gives the squared-norm bound, without a projection theorem
on an infinite-dimensional space. -/

variable {β : Type} [Fintype β]
open Mediation.Cell (density)

namespace Orbit
variable (o : Orbit β) (m : Mixture)

def transferred (B : Sq β) (x : Axis) (r t : ℝ) :=
  (-x.z*m.b)*(m.f t * o.diagB B (t+1)) + (r*m.b)*(m.f t * o.edgeB B x.w t)

def signal (B : Sq β) (x : Axis) (r t : ℝ) :=
  dp (o.combined m x r t) (B *ᵥ o.v t)

theorem signal_eq {B : Sq β} (hb : B.IsHermitian) (x : Axis) (r t : ℝ) :
    o.signal m B x r t = density m.h t * o.integrand B x m.a m.b r t +
      (o.transferred m B x r (t-1)-o.transferred m B x r t) := by
  rw [signal,combined,dp_add,dp_scale,dp_scale,transverse,dp_add,dp_scale,dp_scale,
    o.forward_bell,o.backward_bell _ _ hb,transferred,transferred,integrand,sub_add_cancel]
  have he : dp (o.v t) (B *ᵥ o.v t) = o.diagB B t := rfl
  rw [he,Mixture.z,Mixture.left,Mixture.right]
  unfold Mixture.f
  linear_combination (density m.h t * r * o.edgeB B x.w t)*m.total

theorem signal_integral [DecidableEq β] {B : Sq β} (hb : Binary B) (x : Axis) (r : ℝ) :
    Integrable (o.signal m B x r) volume ∧
    (∫ t, o.signal m B x r t) = o.corr B x m.h m.a m.b r := by
  have hf := o.corr_int m.hh hb x m.a m.b r
  have hi : Integrable (o.transferred m B x r) volume :=
    ((o.diag_int m.hh hb 1).const_mul _).add ((o.edge_int m.hh hb x.w).const_mul _)
  have he : o.signal m B x r = fun t => density m.h t * o.integrand B x m.a m.b r t +
      (o.transferred m B x r (t-1)-o.transferred m B x r t) :=
    funext (o.signal_eq m (hermitian hb) x r)
  have hd : Integrable (fun t => o.transferred m B x r (t-1)-o.transferred m B x r t) volume :=
    (hi.comp_sub_right 1).sub hi
  rw [he]
  refine ⟨hf.add hd,?_⟩
  rw [integral_add hf hd,integral_sub (hi.comp_sub_right 1) hi,
    integral_sub_right_eq_self,sub_self,add_zero,corr]

theorem estimate_integral (x : Axis) (r : ℝ) :
    Integrable (o.estimate m x r) volume ∧
    (∫ t, o.estimate m x r t) =
      x.z^2*(1-m.R*m.J) + r^2*‖x.w‖^2 + 2*r*x.z*(∫ t, o.interference m x.w t) := by
  have hi : Integrable (fun t => m.g t-m.R*m.w t) volume := m.gi.sub (m.wi.const_mul _)
  have hj : Integrable (fun t => x.z^2*(m.g t-m.R*m.w t) + r^2*‖x.w‖^2*m.g t) volume :=
    (hi.const_mul _).add (m.gi.const_mul _)
  have hk := (o.interference_int m x.w).const_mul (2*r*x.z)
  refine ⟨hj.add hk,?_⟩
  unfold estimate
  rw [integral_add hj hk,integral_add (hi.const_mul _) (m.gi.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul,integral_sub m.gi (m.wi.const_mul _),
    integral_const_mul,m.gt,mul_one,Mixture.J]

theorem energy [DecidableEq β] {B : Sq β} (hb : Binary B) (x : Axis) (r : ℝ) :
    o.corr B x m.h m.a m.b r ^ 2 ≤
      x.z^2*(1-m.R*m.J) + r^2*‖x.w‖^2 + 2*r*x.z*(∫ t, o.interference m x.w t) := by
  let s := o.corr B x m.h m.a m.b r
  obtain ⟨hi,he⟩ := o.signal_integral m hb x r
  obtain ⟨hj,hf⟩ := o.estimate_integral m x r
  have hh := integral_mono (hi.const_mul (2*s)) (hj.add (m.gi.const_mul (s^2)))
    (o.step m hb x r s)
  simp only [Pi.add_apply] at hh
  rw [integral_add hj (m.gi.const_mul _),integral_const_mul,integral_const_mul,m.gt,he,hf] at hh
  unfold s at hh
  linarith only [hh]

theorem energy_pair [DecidableEq β] {L R : Sq β} (hl : Binary L) (hr : Binary R)
    (x y : Axis) (r : ℝ) :
    o.corr L x m.h m.a m.b r ^ 2 + o.corr R y m.h m.a m.b r ^ 2 ≤
      (x.z^2+y.z^2)*(1-m.R*m.J) + r^2*(2-(x.z^2+y.z^2)) +
        2*r*(∫ t, o.interference m (x.z*x.w+y.z*y.w) t) := by
  simp_rw [o.interference_linear]
  rw [integral_add ((o.interference_int m x.w).const_mul _)
    ((o.interference_int m y.w).const_mul _),integral_const_mul,integral_const_mul]
  linear_combination o.energy m hl x r + o.energy m hr y r + r^2*x.unit + r^2*y.unit

end Orbit

end Mediation.Planes
