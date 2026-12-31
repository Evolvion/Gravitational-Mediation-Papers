import Mediation.ScalarColumns

/-! Exact summation of the three contributions to the weighted column
cost. The direction-independent term is W and the two harmonic arrays
are precisely the declared O and D. -/

noncomputable section
namespace Mediation.Planes.ScalarTest
open scoped Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory Matrix Mediation.Field Mediation.Overlap
open Mediation.Twin Mediation.Ridge
open Mediation.Cell (site cubic indices pop splineError)
set_option maxHeartbeats 2400000

variable {ω h q v I : ℝ} {n m : ℤ} {F g : ℤ → ℝ}
variable {β : Type} [Fintype β]

def wave (n : ℤ) (s : Finset ℤ) (A : ℤ → ℝ) (ν : ℝ) (c : ℂ) (σ : ℝ) :=
  ∑ j ∈ s, A j * (c*rot (-ν) (site n j σ)).re

theorem quad_sum (w : ScalarTest ω h n m F g q v I) :
    ∑ j ∈ grid n m, (quadLeft n F g j + quadRight n F g (j-n)) = W n m F g := by
  have l (j) (hj : j ∉ indices m) : quadLeft n F g j = 0 := by
    simp [quadLeft,w.edge_off _ hj]
  have k (j) (hj : j ∉ indices m) : quadRight n F g j = 0 := by
    simp [quadRight,w.edge_off _ hj]
  rw [lattice w.step l k,W]
  apply Finset.sum_congr rfl
  intro j _
  unfold quadLeft quadRight
  linear_combination edge n F g j*w.edge_share j

theorem cross_sum (w : ScalarTest ω h n m F g q v I) (o : Orbit β) (c : ℂ) (σ : ℝ) :
    ∑ j ∈ grid n m, (crossLeft o c n F g q σ j + crossRight o c n F g q σ (j-n)) =
      wave n (indices m) (D n F g q) o.ω (c*o.γ) σ := by
  have l (j) (hj : j ∉ indices m) : crossLeft o c n F g q σ j = 0 := by
    simp [crossLeft,w.edge_off _ hj]
  have k (j) (hj : j ∉ indices m) : crossRight o c n F g q σ j = 0 := by
    simp [crossRight,w.edge_off _ hj]
  rw [lattice w.step l k,wave]
  apply Finset.sum_congr rfl
  intro j _
  unfold crossLeft crossRight D Orbit.gram Orbit.phase
  rw [mul_right_comm c _ o.γ]
  ring

theorem overlap_sum (w : ScalarTest ω h n m F g q v I) (ν : ℝ) (c : ℂ) (σ : ℝ) :
    ∑ j ∈ grid n m, O n F g j * (c*rot (-ν) (site n j σ)).re =
      wave n (middle n m) (O n F g) ν c σ := by
  unfold wave
  symm
  apply Finset.sum_subset (mid_sub w.step m)
  intro j _ hj
  rw [w.overlap_off _ hj,zero_mul]

def baseline (n m : ℤ) (F g : ℤ → ℝ) (q r : ℝ) (x : Axis) :=
  x.z^2*Z n m F g q + r^2*‖x.w‖^2 * W n m F g

def estimate (o : Orbit β) (x : Axis) (n m : ℤ) (F g : ℤ → ℝ) (q r σ : ℝ) :=
  baseline n m F g q r x +
  r^2 * wave n (middle n m) (O n F g) (2*o.ω) (x.w^2*γ₂ o) σ +
  2*r*x.z * wave n (indices m) (D n F g q) o.ω (x.w*o.γ) σ

theorem cost_sum (w : ScalarTest ω h n m F g q v I) (o : Orbit β)
    (x : Axis) (r σ : ℝ) :
    ∑ j ∈ grid n m, cost (column o x n F g q r j (site n j σ))/g j =
      estimate o x n m F g q r σ := by
  unfold estimate baseline Z
  rw [← w.quad_sum,← w.overlap_sum,← w.cross_sum,
    Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  exact column_cost o x w.step (w.pos j hj) F q r σ

def observed (o : Orbit β) (B : Sq β) (x : Axis) (n m : ℤ) (F : ℤ → ℝ) (q r σ : ℝ) :=
  ∑ j ∈ indices m, F j*o.integrand B x (pop q) (1-pop q) r (site n j σ)

theorem weighted [DecidableEq β] (w : ScalarTest ω h n m F g q v I) (o : Orbit β)
    {B : Sq β} (hb : Binary B) (x : Axis) (r s σ : ℝ) :
    2*s*observed o B x n m F q r σ ≤ estimate o x n m F g q r σ + s^2 := by
  have p (j : ℤ) (hj : j ∈ grid n m) :
      2*s*signal o B x n F g q r j σ ≤
        cost (column o x n F g q r j (site n j σ))/g j + s^2*g j :=
    scaled_step (w.pos j hj) ((contract hb _).trans_eq (o.cost_v _)) s
  have e := Finset.sum_le_sum p
  rw [← Finset.mul_sum,w.signal_sum o (hermitian hb),Finset.sum_add_distrib,
    w.cost_sum,← Finset.mul_sum,w.mass,mul_one] at e
  exact e

end Mediation.Planes.ScalarTest
