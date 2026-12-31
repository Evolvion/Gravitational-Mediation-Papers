import Mediation.PlaneLaw

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Bridge from the raw path law to the continuous two-axis test.
The dimensionless data have a stationary orbit and frequency ω ≥ 2h
for every C ≥ 1. -/

variable {β : Type} [Fintype β]
open Mediation.Cell (density)

namespace Orbit
variable (o : Orbit β)

theorem joint_contract (p : Bool → ℝ) (u t : ℝ) (A : Sq Bool) (B : Sq β) :
    expectation (o.joint p u t) (A ⊗ₖ B) =
      (∑ i, ∑ k, o.coeff p u i k t * A k i *
        form B (o.v (t+bit k)) (o.v (t+bit i))).re := by
  rw [expectation,trace,Fintype.sum_prod_type]
  simp only [Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,joint,Matrix.of_apply,
    kronecker_apply,form_sum,Finset.mul_sum]
  apply congrArg Complex.re
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem phase_star (ω t : ℝ) : conj (rot (-ω) t) = rot ω t := by
  unfold rot
  rw [← Complex.exp_conj]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  congr 1
  ring

theorem joint_spin (p : Bool → ℝ) (u t : ℝ) (x : Axis) {B : Sq β} (hb : B.IsHermitian) :
    expectation (o.joint p u t) (x.spin ⊗ₖ B) =
      o.integrand B x (p false^2) (p true^2) (2*p false*p true*u) t := by
  rw [o.joint_contract]
  have h₀ : rot 0 t = 1 := by simp [rot]
  have hs : form B (o.v t) (o.v (t+1)) = conj (form B (o.v (t+1)) (o.v t)) :=
    form_swap hb _ _
  simp [Axis.spin,polar,coeff,bit,h₀,integrand,diagB,edgeB,phase,hs,← phase_star o.ω t,
    Complex.mul_re,Complex.mul_im]
  ring

theorem test_spin (p : Bool → ℝ) (hp : ∀ i, 0 ≤ p i) (h u : ℝ) (x : Axis)
    {B : Sq β} (hb : B.IsHermitian) :
    (∫ t, density h t * expectation (o.joint p u t) (x.spin ⊗ₖ B)) =
      o.corr B x h (p false^2) (p true^2) (2*√(p false^2*p true^2)*u) := by
  rw [← mul_pow,Real.sqrt_sq (mul_nonneg (hp _) (hp _)),← mul_assoc]
  simp_rw [o.joint_spin p u _ x hb,corr]

end Orbit

def TwoAxis (h ω₀ V : ℝ) : Prop :=
  ∀ {β : Type} [Fintype β] [DecidableEq β] (o : Orbit β), ω₀ ≤ o.ω →
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
  ∀ L R : Sq β, Binary L → Binary R →
  ∀ x y : Axis, Perp x y →
  o.corr L x h a b (2*√(a*b)*V)^2 + o.corr R y h a b (2*√(a*b)*V)^2 ≤ 1

theorem gap_eq (X : Bool → ℝ) {C : ℝ} (hc : 0<C) :
    gap X ^ 2 = 2*C*scaleH X C := by
  unfold gap scaleH
  field_simp

theorem raw_axes {C D : ℝ} (hc : 1 ≤ C) (hd : 0 ≤ D) (r : Run)
    (hh : 0 < scaleH r.loc C)
    (h : TwoAxis (scaleH r.loc C) (2*scaleH r.loc C) (exp (-decayD r.loc D))) :
    |score r C D| ≤ 2 := by
  have hc' := zero_lt_one.trans_le hc
  apply to_spins hc'.le hd
  intro p y a b hn hp hy
  apply axes_bound (r.hb _) (r.hb _)
    (law_positive hc'.le hd _ _ ((ray_pos _).kronecker (ray_pos _))) (state_norm _ _ _ _ hp hy)
  intro x z ho
  have hk := gap_eq r.loc hc'
  rw [← joint_average r.loc r.Y p hy D hh hk,← joint_average r.loc r.Y p hy D hh hk,
    Orbit.test_spin _ _ hn _ _ _ (hermitian (r.hb _)),
    Orbit.test_spin _ _ hn _ _ _ (hermitian (r.hb _))]
  refine h _ ?_ _ _ (sq_nonneg _) (sq_nonneg _) hp _ _ (r.hb _) (r.hb _) _ _ ho
  change _ ≤ gap r.loc ^ 2
  rw [hk]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hc) hh.le]

end Mediation.Planes
