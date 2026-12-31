import Mediation.TripleChecked
import Mediation.TripleDecision
import Mediation.OffsetFourier

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge
/-! End-to-end matrix-corner checker. The integer test and the
offset interval scan together imply the real quadrature inequality. -/

namespace TripleNat.Batch
open Mediation.Cell (pop indices splineError)

variable {p : Batch} {q v : ℝ}

theorem Input.spectrum (i : p.Input q v) (hQ : p.Q = 10^24)
    (hlen : 3*p.n ≤ 16384) (hv : p.verify = true) : p.SpectrumOK q := by
  simp only [verify,Bool.and_eq_true] at hv
  have hr : Offset.Rounded p.Q (-p.n) (2*p.n) (MatrixTest.O p.realU q p.realE)
      (fun j => (p.output j).O) := by
    intro j hj
    simpa only [Int.cast_natCast] using i.O hv.1.1 j hj
  have hl : p.spec.length ≤ 16384 := by
    rw [spec,Offset.sample,List.length_map,List.length_range]
    omega
  have hw : 0 < 2*p.ω := mul_pos (by norm_num) i.bound
  intro ν hν
  apply Offset.matrix_sound hQ i.step hw hr hl hv.2
  push_cast
  exact mul_le_mul_of_nonneg_left hν (by norm_num)

theorem verify_checked (p : Batch) (i : p.Input q v) (hQ : p.Q = 10^24)
    (hlen : 3*p.n ≤ 16384) (hv : p.verify = true) :
    Cell.Checked p.ω p.h p.n p.m p.realF q v p.I :=
  (i.test hv (i.spectrum hQ hlen hv)).checked

end TripleNat.Batch

end Mediation.Planes
