import Mediation.BandNodes

/-! Equivalence of the unrolled powering code to the simple recurrence. -/

noncomputable section
namespace Mediation.Band
open Mediation.Cell Mediation.Planes
open Real

theorem raise_step (b j n : ℕ) :
    raise b (n+1) j = stepPow b (raise b n (j/2)) j := by
  rw [raise,stepPow]
  simp only [Bool.cond_eq_ite,Nat.beq_eq]
  rfl

theorem expansion_eq (b j : ℕ) : expansion b j = raise b 28 j := by
  unfold expansion
  rw [show j.div 1 = j from Nat.div_one j]
  conv =>
    rhs
    simp only [raise_step,Nat.div_div_eq_div_mul]
    norm_num
  rfl

theorem value_eq (v : Nodes) (t : ℕ) :
    v.value t = Q*v.z*raise v.b 28 t*v.poly t/(6*v.w^2*P^2) := by
  rw [Nodes.value,expansion_eq]
  rfl

end Mediation.Band
