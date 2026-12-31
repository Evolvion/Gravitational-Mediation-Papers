import Mediation.HeraldBellNeg
import Mediation.CompactProducts

/-! Convex-roof concurrence as the infimum of pure-state costs over
finite normalized ensembles. The graph before minimizing is compact.
This avoids assuming continuity of an entanglement measure at a
singular state or an output with small success probability. -/

noncomputable section
namespace Mediation.Herald
open Matrix Set
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

def pureGraph : Set (Native × ℝ) :=
  (fun A : Local => (projector A,cost A)) '' {A | mass A = 1}

def ensembles := convexHull ℝ pureGraph

def nativeConc (ρ : Native) : ℝ := sInf {c | (ρ,c) ∈ ensembles}

theorem mass_cont : Continuous mass := by
  simp_rw [show mass = fun A : Local => ∑ i, ∑ j, ‖A i j‖^2 from funext mass_entries]
  exact continuous_finsetSum _ (fun i _ =>
    continuous_finsetSum _ (fun j _ => (continuous_id.matrix_elem i j).norm.pow 2))

theorem pure_compact : IsCompact pureGraph := by
  have box : IsCompact {A : Local | ∀ i j, A i j ∈ Metric.closedBall (0:ℂ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => isCompact_closedBall _ _))
  have p : IsCompact {A | mass A = 1} := by
    refine box.of_isClosed_subset (isClosed_eq mass_cont continuous_const) ?_
    intro A h i j
    rw [Metric.mem_closedBall,dist_zero_right]
    change mass A = 1 at h
    rw [mass_entries] at h
    have q := Finset.single_le_sum (f:=fun i => ∑ j, ‖A i j‖^2)
      (fun a _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ i)
    have b := Finset.single_le_sum (f:=fun j => ‖A i j‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    exact le_of_sq_le_sq (by rw [one_pow]; exact (b.trans q).trans_eq h) (by norm_num)
  apply p.image
  refine Continuous.prodMk ?_ ?_
  · apply continuous_matrix
    intro i j
    simp only [projector_apply]
    exact (continuous_id.matrix_elem _ _).mul
      (continuous_star.comp (continuous_id.matrix_elem _ _))
  · exact continuous_const.mul continuous_id.matrix_det.norm

theorem ensembles_compact : IsCompact ensembles := Mediation.Field.compact_hull pure_compact

theorem correction_ensemble {ρ c} (h : (ρ,c) ∈ ensembles) : Correction ρ c := by
  let S : Set (Native × ℝ) := {u | Correction u.1 u.2}
  have v : Convex ℝ S := by
    intro x hx y hy a b ha hb _
    exact Correction.add (Correction.smul hx ha) (Correction.smul hy hb)
  refine convexHull_min (s:=pureGraph) ?_ v h
  rintro _ ⟨A,hA,rfl⟩
  exact correction_pure A (show 0 < mass A by rw [show mass A = 1 from hA]; norm_num)

theorem ensemble_cost {ρ c} (h : (ρ,c) ∈ ensembles) :
    2*nativeNeg ρ ≤ nativeConc ρ ∧ nativeConc ρ ≤ c := by
  refine ⟨le_csInf ⟨c,h⟩ (fun _ e => (correction_ensemble e).neg_le),
    csInf_le ⟨0,fun _ e => (correction_ensemble e).nonneg⟩ h⟩

theorem pure_mem (A : Local) (ha : mass A = 1) :
    (projector A,cost A) ∈ ensembles :=
  subset_convexHull ℝ _ ⟨A,ha,rfl⟩

end Mediation.Herald
