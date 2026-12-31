import Mediation.Witness
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Maps.Proper.Basic

/-! Closedness of the finite-probe separable cone.

Carathéodory supplies a finite bound on the number of terms in a convex
combination. Compactness then follows by taking a finite union of compact
images of products of simplices and subnormalized positive matrices.
No bound on the dimension of a discarded system is involved. -/

noncomputable section
namespace Mediation.Field
open scoped Kronecker ComplexOrder
open Matrix
set_option maxHeartbeats 1300000

/-- Compact convex hull in a finite-dimensional real space. -/
theorem compact_hull {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace V] [ContinuousAdd V]
    [ContinuousSMul ℝ V] {s : Set V} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let weights (n : ℕ) := {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hw (n : ℕ) : CompactSpace (weights n) := by
    have hc : IsCompact {w : Fin n → ℝ | ∀ i, w i ∈ Set.Icc (0:ℝ) 1} :=
      isCompact_pi_infinite fun _ => isCompact_Icc
    apply isCompact_iff_compactSpace.mp
    refine hc.of_isClosed_subset ?_ ?_
    · apply IsClosed.inter
      · change IsClosed {w : Fin n → ℝ | ∀ i, 0 ≤ w i}
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    · intro w hz i
      exact ⟨hz.1 i, (Finset.single_le_sum (f:=w)
        (fun j _ => hz.1 j) (Finset.mem_univ _)).trans_eq hz.2⟩
  let mix (n : ℕ) (u : weights n × (Fin n → s)) : V :=
    ∑ i, u.1.val i • (u.2 i).val
  have hc (n : ℕ) : Continuous (mix n) := by
    unfold mix
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  have eq : convexHull ℝ s =
      ⋃ n ∈ Set.Iic (Module.finrank ℝ V + 1), Set.range (mix n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, _, z, w, hz, hi, hw, hsum, rfl⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      have bound := hi.card_le_finrank_succ.trans (Nat.add_le_add_right
        (Submodule.finrank_le (vectorSpan ℝ (Set.range z))) 1)
      let e := (Fintype.equivFin ι).symm
      refine Set.mem_biUnion bound ?_
      refine ⟨(⟨fun i => w (e i), fun i => (hw _).le, (e.sum_comp w).trans hsum⟩,
        fun i => ⟨z (e i),hz (Set.mem_range_self _)⟩),?_⟩
      exact e.sum_comp (fun i => w i • z i)
    · intro hx
      obtain ⟨n,_,u,rfl⟩ := Set.mem_iUnion₂.mp hx
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => u.1.property.1 i)
        u.1.property.2 (fun i _ => subset_convexHull ℝ s (u.2 i).property)
  rw [eq]
  exact (Set.finite_Iic _).isCompact_biUnion fun n _ => isCompact_range (hc n)

variable {α β : Type*} [Fintype α] [Fintype β]

def subdensity (ι : Type*) [Fintype ι] : Set (Sq ι) :=
  {X | X.PosSemidef ∧ X.trace.re ≤ 1}

theorem entry_bound {X : Sq α} (hp : X.PosSemidef) (i j : α) :
    ‖X i j‖ ≤ X.trace.re := by
  have h (a : α) : 0 ≤ (X a a).re := (Complex.nonneg_iff.mp hp.diag_nonneg).1
  have hd (a : α) : (X a a).re ≤ X.trace.re := by
    simp only [Matrix.trace,Complex.re_sum,Matrix.diag_apply]
    exact Finset.single_le_sum (f:=fun a => (X a a).re) (fun u _ => h u) (Finset.mem_univ _)
  have he := off_diagonal (hp.submatrix ![i,j])
  change ‖X i j‖^2 ≤ (X i i).re * (X j j).re at he
  have hn := (Complex.nonneg_iff.mp hp.trace_nonneg).1
  apply le_of_sq_le_sq _ hn
  rw [sq X.trace.re]
  exact he.trans (mul_le_mul (hd i) (hd j) (h j) hn)

theorem compact_subdensity (ι : Type*) [Fintype ι] : IsCompact (subdensity ι) := by
  have hbox : IsCompact {X : Sq ι | ∀ i j, X i j ∈ Metric.closedBall (0:ℂ) 1} := by
    exact isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ =>
      isCompact_closedBall (0:ℂ) 1
  refine hbox.of_isClosed_subset ?_ ?_
  · exact Matrix.posSemidef_is_closed.inter
      (isClosed_le (Complex.continuous_re.comp continuous_id.matrix_trace) continuous_const)
  · intro X hX i j
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (entry_bound hX.1 i j).trans hX.2

def productHull (ι κ : Type*) [Fintype ι] [Fintype κ] : Set (Pair ι κ) :=
  convexHull ℝ ((fun p : Sq ι × Sq κ => p.1 ⊗ₖ p.2) '' (subdensity ι ×ˢ subdensity κ))

theorem compact_products (ι κ : Type*) [Fintype ι] [Fintype κ] :
    IsCompact (productHull ι κ) := by
  apply compact_hull
  refine ((compact_subdensity ι).prod (compact_subdensity κ)).image ?_
  exact continuous_matrix fun i j =>
    (continuous_fst.matrix_elem i.1 j.1).mul (continuous_snd.matrix_elem i.2 j.2)

end Mediation.Field
