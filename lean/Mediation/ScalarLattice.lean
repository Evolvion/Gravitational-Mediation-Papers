import Mediation.PlaneCheck
import Mediation.PlaneColumns

/-! Scalar corner test. Extending an edge array by zero and shifting its
right-hand contribution by n uses every edge exactly once. -/

noncomputable section
namespace Mediation.Planes.ScalarTest
open scoped Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory Matrix Mediation.Field Mediation.Overlap
open Mediation.Twin Mediation.Ridge
open Mediation.Cell (site cubic indices pop splineError)
set_option maxHeartbeats 2400000

variable {ω h q v I : ℝ} {n m : ℤ} {F g : ℤ → ℝ}

theorem left_sub (hn : 0 < n) (m : ℤ) : indices m ⊆ grid n m := by
  intro j hj
  rw [indices,Finset.mem_Ico] at hj
  rw [grid,Finset.mem_Ico]
  omega

theorem right_mem (hn : 0 < n) {j : ℤ} (hj : j ∈ indices m) : j+n ∈ grid n m := by
  rw [indices,Finset.mem_Ico] at hj
  rw [grid,Finset.mem_Ico]
  omega

theorem mid_sub (hn : 0 < n) (m : ℤ) : middle n m ⊆ grid n m := by
  intro j hj
  rw [middle,Finset.mem_Ico] at hj
  rw [grid,Finset.mem_Ico]
  omega

theorem lattice (hn : 0 < n) {A B : ℤ → ℝ}
    (l : ∀ j ∉ indices m, A j=0) (r : ∀ j ∉ indices m, B j=0) :
    ∑ j ∈ grid n m, (A j+B (j-n)) = ∑ j ∈ indices m, (A j+B j) := by
  have a := Finset.sum_subset (left_sub hn m) (fun j _ hj => l j hj)
  have sub : indices m ⊆ Finset.Ico (-m + -n) (m+n + -n) := by
    intro j hj
    rw [indices,Finset.mem_Ico] at hj
    rw [Finset.mem_Ico]
    omega
  have b := Finset.sum_subset sub (fun j _ hj => r j hj)
  rw [← Finset.sum_Ico_add] at b
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,a,b]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [sub_eq_add_neg,add_comm]

theorem edge_off (w : ScalarTest ω h n m F g q v I) (j : ℤ) (hj : j ∉ indices m) :
    edge n F g j = 0 := by rw [edge,w.off _ hj,zero_div]

theorem edge_share (w : ScalarTest ω h n m F g q v I) (j : ℤ) :
    (g j+g (j+n))*edge n F g j = F j := by
  by_cases hj : j ∈ indices m
  · have p := add_pos (w.pos _ (left_sub w.step m hj)) (w.pos _ (right_mem w.step hj))
    rw [edge,mul_div_cancel₀ _ p.ne']
  · rw [w.edge_off j hj,w.off j hj,mul_zero]

theorem overlap_off (w : ScalarTest ω h n m F g q v I) (j : ℤ) (hj : j ∉ middle n m) :
    O n F g j = 0 := by
  rw [middle,Finset.mem_Ico] at hj
  by_cases he : j ∈ indices m
  · have k : j-n ∉ indices m := by
      rw [indices,Finset.mem_Ico] at he ⊢
      omega
    rw [O,w.edge_off _ k,mul_zero]
  · rw [O,w.edge_off _ he,mul_zero,zero_mul]

theorem site_back (hn : 0 < n) (j : ℤ) (σ : ℝ) :
    site n (j-n) σ = site n j σ - 1 := by
  have e := Mediation.Cell.site_shift hn (j-n) σ
  rw [sub_add_cancel] at e
  linarith only [e]

end Mediation.Planes.ScalarTest
