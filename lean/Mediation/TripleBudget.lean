import Mediation.TripleCycle

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Each directed integer bound remains valid after summing
all three groups of triples over the center lattice. -/

namespace TripleNat.Batch
open Mediation.Cell (pop indices splineError)

variable {p : Batch} {q v : ℝ}


namespace Input
variable (i : p.Input q v) (hv : p.OK = true)
include i hv

theorem entry (j : ℤ) (hj : j ∈ centers p.n) :
    (p.U j).Sound p.Q p.a p.b p.E p.H q :=
  (p.U j).sound i.positive i.scale i.a i.b i.pop i.live i.coherence (ok_entry hv j hj)

theorem base :
    MatrixTest.base p.n p.realU q p.realE ≤ (p.number TripleOut.base:ℝ) := by
  rw [number_eq p TripleOut.base rfl (fun _ _ => rfl)]
  exact Finset.sum_le_sum fun j hj => (i.entry hv j hj).base

theorem Z :
    (p.number TripleOut.Z:ℝ) ≤ MatrixTest.Z p.n p.realU q := by
  rw [number_eq p TripleOut.Z rfl (fun _ _ => rfl)]
  exact Finset.sum_le_sum fun j hj => (i.entry hv j hj).Z

theorem Y :
    MatrixTest.Y p.n p.realU q p.realE ≤ (p.number TripleOut.Y:ℝ) := by
  rw [number_eq p TripleOut.Y rfl (fun _ _ => rfl)]
  exact Finset.sum_le_sum fun j hj => (i.entry hv j hj).Y

theorem D :
    MatrixTest.D p.n p.realU q p.realE ≤ (p.number TripleOut.D:ℝ) := by
  rw [number_eq p TripleOut.D rfl (fun _ _ => rfl)]
  exact Finset.sum_le_sum fun j hj => (i.entry hv j hj).D

theorem C₁ :
    (p.number TripleOut.C₁:ℝ) ≤ MatrixTest.C₁ p.n p.realU q := by
  rw [number_eq p TripleOut.C₁ rfl (fun _ _ => rfl)]
  exact Finset.sum_le_sum fun j hj => (i.entry hv j hj).C₁

theorem C₂ :
    (p.number TripleOut.C₂:ℝ) ≤ MatrixTest.C₂ p.n p.realU q := by
  rw [number_eq p TripleOut.C₂ rfl (fun _ _ => rfl)]
  exact Finset.sum_le_sum fun j hj => (i.entry hv j hj).C₂

theorem O (j : ℤ) (hj : j ∈ centers p.n) :
    |MatrixTest.O p.realU q p.realE j - ((p.output j).O:ℝ)/p.Q| ≤ 1/(p.Q:ℝ) :=
  (i.entry hv j hj).O

theorem O_envelope :
    MatrixTest.envelope p.n p.realU q p.realE ≤ (p.envelope:ℝ) := by
  rw [envelope,summed_eq p TripleOut.O rfl (fun _ _ => rfl),total_eq,
    Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_natCast,
    Rat.cast_natCast,Nat.cast_sum,add_div,Finset.sum_div]
  have he : (count (-p.n) (2*p.n):ℝ)/(p.Q:ℝ) = ∑ _j ∈ centers p.n, (1:ℝ)/p.Q := by
    rw [Finset.sum_const,nsmul_eq_mul,centers,Int.card_Ico,count]
    ring
  rw [he,show Finset.Ico (-p.n) (2*p.n) = centers p.n by rfl,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  have hh := i.O hv j hj
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hh).1,
    (by positivity : 0 ≤ ((p.output j).O:ℝ)/p.Q)],by linarith only [(abs_le.mp hh).2]⟩

omit i hv in
theorem D_positive :
    0 ≤ MatrixTest.D p.n p.realU q p.realE := by
  apply Finset.sum_nonneg
  intro j _
  unfold Triple.D realU realize
  positivity

theorem A :
    (p.A:ℝ) ≤ MatrixTest.A p.n p.m p.realF p.realU q p.realE p.h p.I := by
  rw [Batch.A,MatrixTest.A,error]
  push_cast
  rw [tail_eq]
  unfold splineError
  linarith only [i.base hv]

theorem B (hη : p.η < 1) :
    (p.B:ℝ) ≤ MatrixTest.B p.n p.realU q p.realE p.η := by
  rw [Batch.B,MatrixTest.B]
  push_cast
  exact sub_le_sub (sub_le_sub (i.Z hv) (div_le_div_of_nonneg_right (i.Y hv)
    (sub_nonneg.mpr (by exact_mod_cast hη.le)))) (i.O_envelope hv)
end Input

end TripleNat.Batch

end Mediation.Planes
