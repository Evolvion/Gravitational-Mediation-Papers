import Mediation.ScalarLattice

/-! Splitting each coherence between its two neighboring lattice sites
represents a single Bob measurement by a weighted real inner product. -/

noncomputable section
namespace Mediation.Planes.ScalarTest
open scoped Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory Matrix Mediation.Field Mediation.Overlap
open Mediation.Twin Mediation.Ridge
open Mediation.Cell (site cubic indices pop splineError)
set_option maxHeartbeats 2400000

variable {ω h q v I : ℝ} {n m : ℤ} {F g : ℤ → ℝ}
variable {β : Type} [Fintype β]

def amplitude (q v : ℝ) := 2*√(pop q*(1-pop q))*v

theorem amplitude_sq (q v : ℝ) : amplitude q v ^ 2 = coherenceSq q v := by
  rw [amplitude,mul_pow,mul_pow,Real.sq_sqrt
    (mul_nonneg (Cell.pop_nonneg _) (Cell.complement_pos _).le),coherenceSq]
  ring

def column (o : Orbit β) (x : Axis) (n : ℤ) (F g : ℤ → ℝ) (q r : ℝ) (j : ℤ) (t : ℝ) :=
  (x.z*z n F q j) • o.v t +
  (r*g j*edge n F g j) • o.forward x.w t +
  (r*g j*edge n F g (j-n)) • o.backward x.w t

def signal (o : Orbit β) (B : Sq β) (x : Axis)
    (n : ℤ) (F g : ℤ → ℝ) (q r : ℝ) (j : ℤ) (σ : ℝ) :=
  dp (column o x n F g q r j (site n j σ)) (B *ᵥ o.v (site n j σ))

def first (o : Orbit β) (B : Sq β) (x : Axis)
    (n : ℤ) (F g : ℤ → ℝ) (q r σ : ℝ) (j : ℤ) :=
  x.z*pop q*F j*o.diagB B (site n j σ) + r*g j*edge n F g j*o.edgeB B x.w (site n j σ)

def second (o : Orbit β) (B : Sq β) (x : Axis)
    (n : ℤ) (F g : ℤ → ℝ) (q r σ : ℝ) (j : ℤ) :=
  -x.z*(1-pop q)*F j*o.diagB B (site n j σ+1) +
  r*g (j+n)*edge n F g j*o.edgeB B x.w (site n j σ)

theorem signal_split (o : Orbit β) {B : Sq β} (hb : B.IsHermitian) (x : Axis)
    (hn : 0 < n) (F g : ℤ → ℝ) (q r σ : ℝ) (j : ℤ) :
    signal o B x n F g q r j σ =
      first o B x n F g q r σ j + second o B x n F g q r σ (j-n) := by
  have e (t : ℝ) : dp (o.v t) (B *ᵥ o.v t) = o.diagB B t := rfl
  rw [signal,column,dp_add,dp_add,dp_scale,dp_scale,dp_scale,
    o.forward_bell,o.backward_bell _ _ hb,e,first,second,site_back hn,
    sub_add_cancel,sub_add_cancel,z]
  ring

theorem signal_sum (w : ScalarTest ω h n m F g q v I) (o : Orbit β)
    {B : Sq β} (hb : B.IsHermitian) (x : Axis) (r σ : ℝ) :
    ∑ j ∈ grid n m, signal o B x n F g q r j σ =
      ∑ j ∈ indices m, F j*o.integrand B x (pop q) (1-pop q) r (site n j σ) := by
  have l (j) (hj : j ∉ indices m) : first o B x n F g q r σ j = 0 := by
    simp [first,w.off j hj,w.edge_off j hj]
  have k (j) (hj : j ∉ indices m) : second o B x n F g q r σ j = 0 := by
    simp [second,w.off j hj,w.edge_off j hj]
  simp_rw [signal_split o hb x w.step]
  rw [lattice w.step l k]
  apply Finset.sum_congr rfl
  intro j _
  unfold first second Orbit.integrand
  linear_combination (r*o.edgeB B x.w (site n j σ))*w.edge_share j

end Mediation.Planes.ScalarTest
