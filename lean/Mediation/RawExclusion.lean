import Mediation.PPTBell
import Mediation.ScalarChannel
import Mediation.NoiseOrder

/-! A coarse upper bound u ≤ 1 follows from the partial-transpose
calculation without the finer quadrature in the manuscript. This gives
boundedness for the ordering theorem in every finite register size. -/

noncomputable section
namespace Mediation.Overlap
open scoped Matrix ComplexOrder ComplexConjugate Kronecker
open Matrix Mediation.Field Finset
set_option maxHeartbeats 3200000

theorem input_positive (r : Run) : r.input.PosSemidef := by
  obtain ⟨n,U,V,hu,hv,he⟩ := r.sep
  have eq : r.input = ∑ i, U i ⊗ₖ V i := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [Matrix.sum_apply,kronecker_apply,he]
  rw [eq]
  exact posSemidef_sum _ fun i _ => (hu i).kronecker (hv i)

def matter (r : Run) (C D : ℝ) :=
  Scalar.evolve (C+D) C C 1 (X r) r.Y 1 r.input

theorem raw_entry (r : Run) (C D : ℝ) (s t : Label r) :
    matter r C D s t =
      r.input s t * (damping C (dx r (s,t) + dy r (s,t)) *
        damping D (dx r (s,t)) * rot 1 (action r (s,t))) := by
  simp only [matter,Scalar.evolve,Scalar.raw,hadamard_apply,of_apply,dx,dy,action,
    damping,rot,← Complex.exp_add]
  rw [mul_comm _ (r.input s t)]
  congr 2
  push_cast
  ring

theorem measured (r : Run) (C D : ℝ) :
    score r C D =
    expectation (matter r C D) (bell (r.A false) (r.A true) (r.B false) (r.B true)) := by
  rw [score,expectation,trace,Fintype.sum_prod_type]
  simp only [term,witness,diag_apply,Matrix.mul_apply,raw_entry,bell,Matrix.add_apply,
    Matrix.sub_apply,kroneckerMap_apply]

theorem coarse_bound {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D) (hu : 1 ≤ C*D) (r : Run) :
    |score r C D| ≤ 2 := by
  have hp : (matter r C D).PosSemidef :=
    Scalar.positive (add_nonneg hc hd) hc (by nlinarith) 1 _ _ (by norm_num) (input_positive r)
  have ht : (transposeB (matter r C D)).PosSemidef :=
    Scalar.preserves_ppt (add_nonneg hc hd) hc (by nlinarith) _ _ (by norm_num) (ppt r.sep)
  have hn : (matter r C D).trace = 1 := (Scalar.trace_fixed _ _ _ _ _ _ _ _).trans r.norm
  rw [measured]
  exact ppt_chsh (r.ha _) (r.ha _) (r.hb _) (r.hb _) hp hn ht

end Mediation.Overlap
