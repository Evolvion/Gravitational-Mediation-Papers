import Mediation.TripleDirection

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge
/-! Transfer mass from the lattice to two adjacent edges per center.
Unpaired weights are bounded directly, including both boundaries. -/

variable {β : Type} [Fintype β]
open Mediation.Cell (site cubic indices pop splineError PairTest)

theorem common_support {s t : Finset ℤ} {f : ℤ → ℝ}
    (hs : ∀ j ∉ s, f j = 0) (ht : ∀ j ∉ t, f j = 0) :
    ∑ j ∈ s, f j = ∑ j ∈ t, f j := by
  apply Eq.trans (b := ∑ j ∈ s ∪ t, f j)
  · exact Finset.sum_subset Finset.subset_union_left (fun j _ hj => hs j hj)
  · exact (Finset.sum_subset Finset.subset_union_right (fun j _ hj => ht j hj)).symm

namespace MatrixTest
variable {ω H q v I e η : ℝ} {n m : ℤ} {F : ℤ → ℝ} {b : ℤ → Triple}
    (h : MatrixTest ω H n m F b q v I e η)
include h

theorem active_at (j : ℤ) : b j = Triple.empty ∨ (b j).Active q := by
  by_cases k : j ∈ centers n
  · exact h.active j k
  · exact Or.inl (h.cut j k)

theorem nonnegative (j : ℤ) : 0 ≤ (b j).x ∧ 0 ≤ (b j).y := by
  rcases h.active_at j with hh|hh
  · simp [hh,Triple.empty]
  · exact ⟨hh.x.le,hh.y.le⟩

theorem unsupported {j : ℤ} (hj : j ∉ indices m) :
    (b j).y = 0 ∧ (b (j+n)).x = 0 := by
  have hh := h.cover j
  rw [h.off j hj] at hh
  have hx := (h.nonnegative (j+n)).1
  have hy := (h.nonnegative j).2
  constructor <;> linarith only [hh,hx,hy]

theorem middle_mass (g : ℝ → ℝ) (σ : ℝ) :
    ∑ j ∈ indices m, (b j).y*g (site n j σ) =
    ∑ j ∈ centers n, (b j).y*g (site n j σ) := by
  apply common_support
  · exact fun j hj => by rw [(h.unsupported hj).1,zero_mul]
  · exact fun j hj => by simp [h.cut j hj,Triple.empty]

theorem shifted_mass (g : ℝ → ℝ) (σ : ℝ) :
    ∑ j ∈ indices m, (b (j+n)).x*g (site n j σ) =
    ∑ j ∈ centers n, (b j).x*g (site n j σ-1) := by
  apply Eq.trans (b := ∑ j ∈ (indices m).image (fun j => j+n), (b j).x*g (site n j σ-1))
  · rw [Finset.sum_image (fun _ _ _ _ he => add_right_cancel he)]
    simp only [Cell.site_shift h.step,add_sub_cancel_right]
  apply common_support
  · intro j hj
    have hh : j-n ∉ indices m := fun hk => hj (Finset.mem_image.mpr
      ⟨j-n,hk,sub_add_cancel j n⟩)
    have hx := (h.unsupported hh).2
    rw [sub_add_cancel] at hx
    rw [hx,zero_mul]
  · exact fun j hj => by simp [h.cut j hj,Triple.empty]

theorem unpaired {f : ℝ → ℝ} (hf : ∀ t, f t ≤ 3/2) (σ : ℝ) :
    2*(∑ j ∈ indices m, F j*f (site n j σ)) ≤
      3*tail n m F b + ∑ j ∈ centers n,
      2*((b j).x*f (site n j σ-1)+(b j).y*f (site n j σ)) := by
  let g (t : ℝ) := 3-2*f t
  have hh : ∑ j ∈ indices m, ((b j).y*g (site n j σ)+(b (j+n)).x*g (site n j σ)) ≤
      ∑ j ∈ indices m, F j*g (site n j σ) := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (h.cover j) (by unfold g; linarith only [hf (site n j σ)])
  rw [Finset.sum_add_distrib,h.middle_mass,h.shifted_mass] at hh
  simp only [g,mul_sub,mul_comm _ (3:ℝ),mul_left_comm _ (2:ℝ),Finset.sum_sub_distrib,
    ← Finset.mul_sum] at hh
  rw [tail,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib]
  linarith only [hh]

end MatrixTest
end Mediation.Planes
