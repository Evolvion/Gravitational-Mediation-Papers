import Mediation.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-! Each block is a norm-convergent series of rank-one operators up to
unitary equivalence. In particular compactness holds for the full mode space. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

open InnerProductSpace

@[simp] theorem e_norm (i : ℕ) : ‖e i‖ = 1 := by
  rw [e, lp.norm_single (by norm_num)]
  exact norm_one

def rankTerm (k : ℕ) (u : Disk) (i : ℕ) : Modes →L[ℝ] Modes :=
  value k u i • rankOne ℝ (e i) (e i)

theorem compact_term (k : ℕ) (u : Disk) (i : ℕ) : IsCompactOperator (rankTerm k u i) := by
  have hh : IsCompactOperator (id : ℝ → ℝ) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr inferInstance
  exact ((hh.comp_clm (innerSL ℝ (e i))).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℝ (e i))).smul (value k u i)

theorem finite_compact (k : ℕ) (u : Disk) (T : Finset ℕ) :
    IsCompactOperator (⇑(∑ i ∈ T, rankTerm k u i)) := by
  induction T using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
  | @insert i T hi h =>
    rw [Finset.sum_insert hi]
    exact (compact_term k u i).add h

theorem rank_series (k : ℕ) (u : Disk) : HasSum (rankTerm k u) (eigen k u) := by
  have hs : Summable (rankTerm k u) := by
    apply Summable.of_norm
    have h := (summable_geometric_of_lt_one (sq_nonneg u.val)
      (by linarith [disk_sq u])).mul_left |u.val ^ (k+1)|
    apply h.congr
    intro i
    rw [rankTerm, norm_smul, norm_rankOne, e_norm, one_mul, mul_one, Real.norm_eq_abs,
      value, abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg u.val) i)]
  apply hs.hasSum_iff.mpr
  apply ContinuousLinearMap.ext
  intro x
  have ht : Tendsto (fun T => ∑ i ∈ T, rankTerm k u i) atTop (𝓝 (∑' i, rankTerm k u i)) :=
    hs.hasSum
  let ev : (Modes →L[ℝ] Modes) →L[ℝ] Modes := ContinuousLinearMap.apply ℝ Modes x
  have ht' : Tendsto (fun T => (∑ i ∈ T, rankTerm k u i) x) atTop
      (𝓝 ((∑' i, rankTerm k u i) x)) := (ev.continuous.tendsto _).comp ht
  apply tendsto_nhds_unique ht'
  convert reconstruct (eigen k u x) using 1
  funext T
  rw [synth, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [rankTerm, smul_apply, rankOne_apply, coordinate,
    smul_smul, eigen, mult_apply]

theorem compact (k : ℕ) (u : Disk) : IsCompactOperator (block k u) := by
  let W := (transform k u).toContinuousLinearMap
  have h : IsCompactOperator (eigen k u) :=
    isCompactOperator_of_tendsto (show Tendsto (fun T => ∑ i ∈ T, rankTerm k u i)
      atTop (𝓝 (eigen k u)) from rank_series k u)
      (Eventually.of_forall (finite_compact k u))
  exact (h.comp_clm W).clm_comp W

end Mediation.Harmonic
