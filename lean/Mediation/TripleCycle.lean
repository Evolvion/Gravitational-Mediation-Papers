import Mediation.TripleAccumulation
import Mediation.TripleRoundLower

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Bridge from the integer loops of a matrix batch to finite sums.
The regularity and coverage hypotheses concern only the input data. -/

namespace TripleNat.Batch
open Mediation.Cell (pop indices splineError)

variable {p : Batch} {q v : ℝ}

def realF (p : Batch) (j : ℤ) := (p.F j:ℝ)/p.Q
def realU (p : Batch) (j : ℤ) := (p.U j).realize p.Q p.a p.b
def realE (p : Batch) := (p.E:ℝ)/p.Q

structure Input (p : Batch) (q v : ℝ) : Prop where
  step : 0 < p.n
  bound : 0 < p.ω
  positive : 0 < q
  scale : 0 < p.Q
  a : 0 < p.a
  b : 0 < p.b
  pop : Cell.pop q = (p.a:ℝ)/(p.a+p.b)
  live : 0 < p.E
  coherence : p.E*p.Q ≤ p.H^2
  lower : coherenceSq q v ≤ p.realE
  upper : p.realE ≤ 4*Cell.pop q*(1-Cell.pop q)
  off : ∀ j ∉ indices p.m, p.F j = 0
  cut : ∀ j ∉ centers p.n, p.U j = empty p.Q
  cover : ∀ j : ℤ, (p.U j).r+(p.U (j+p.n)).l ≤ p.F j

theorem accumulate_eq (lo : ℤ) (f : ℤ → ℕ) (n : ℕ) :
    accumulate lo f n = ∑ j ∈ Finset.Ico lo (lo+n), f j := by
  induction n with
  | zero => simp [accumulate]
  | succ k ih =>
    have he : Finset.Ico lo (lo+(k+1:ℕ)) = insert (lo+k) (Finset.Ico lo (lo+k)) := by
      ext t
      simp only [Finset.mem_insert,Finset.mem_Ico]
      omega
    rw [accumulate,he,Finset.sum_insert (by simp),ih,add_comm]

theorem total_eq (lo hi : ℤ) (f : ℤ → ℕ) :
    total lo hi f = ∑ j ∈ Finset.Ico lo hi, f j := by
  rw [total,accumulate_eq,count]
  rcases le_total lo hi with he|he
  · rw [show lo+((hi-lo).toNat:ℤ)=hi by omega]
  rw [Finset.Ico_eq_empty_of_le he,Finset.Ico_eq_empty_of_le (by omega)]

theorem all_ok {lo : ℤ} {n : ℕ} {f : ℤ → Bool} (h : all lo f n = true) :
    ∀ j : ℤ, lo ≤ j → j < lo+n → f j = true := by
  induction n with
  | zero => intro j h₁ h₂; omega
  | succ k ih =>
    rw [all,Bool.and_eq_true] at h
    intro j h₁ h₂
    by_cases hj : j = lo+k
    · rw [hj]; exact h.2
    exact ih h.1 j h₁ (by omega)

theorem ok_entry (h : p.OK = true) (j : ℤ) (hj : j ∈ centers p.n) :
    (p.U j).valid p.Q p.a p.b = true := by
  rw [centers,Finset.mem_Ico] at hj
  rw [OK,totals,fold_ok,count] at h
  exact all_ok h j hj.1 (by omega)

theorem number_eq (p : Batch) (f : TripleOut → ℕ)
    (hz : f ⟨0,0,0,0,0,0,0⟩ = 0) (ha : ∀ x y, f (addOut x y) = f x + f y) :
    (p.number f:ℝ) = ∑ j ∈ centers p.n, (f (p.output j):ℝ)/unit p.Q p.a p.b := by
  rw [number,summed_eq p f hz ha,total_eq,scale,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,
    Nat.cast_mul,Nat.cast_add,Nat.cast_sum,Finset.sum_div]
  rfl

theorem tail_eq (p : Batch) :
    (p.tail:ℝ) = MatrixTest.tail p.n p.m p.realF p.realU := by
  rw [tail,mass_eq,total_eq,total_eq,Rat.cast_div,Rat.cast_sub,Rat.cast_natCast,Rat.cast_natCast,
    Rat.cast_natCast,Nat.cast_sum,Nat.cast_sum,sub_div,Finset.sum_div,Finset.sum_div]
  simp only [Nat.cast_add,add_div,MatrixTest.tail,realF,realU,realize,indices,centers]

end TripleNat.Batch

end Mediation.Planes
