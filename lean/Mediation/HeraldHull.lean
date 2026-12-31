import Mediation.HeraldSeparable

/-! The remaining regular-history hypothesis is about states and
instantaneous Bell-coordinate dynamics alone. Score convexity, the
trace bound, determinant law and treatment of mixtures and singular
limits are consequences. -/

noncomputable section
namespace Mediation.Herald
open Matrix Set
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

/-- Either separable, or a determinant-one product transform of a
Bell endpoint with the specified normalized coordinate history.
No constraints on the scores or on the scale f appear here. -/
inductive Normal : Native → Prop where
  | separable {ρ} (h : Mediation.Field.Separable ρ) : Normal ρ
  | filtered {F G : Local} {s x y z : ℝ} (f : ℝ)
      (hf : F.det = 1) (hg : G.det = 1) (hz : 0 ≤ z) (zy : z ≤ y) (yx : y ≤ x)
      (e : x+y+z=1-s) (h : History s (pair x y z)) :
      Normal (f • localPair F G (core s x y z))

def regular : Set Native := {ρ | ρ.PosSemidef ∧ ρ.trace = 1 ∧ Normal ρ}

theorem normal_cost {ρ : Native} (h : ρ ∈ regular) :
    ∃ c, (ρ,c) ∈ ensembles ∧ Branch c (c/2) ρ.det.re := by
  obtain ⟨hp,ht,n⟩ := h
  cases n with
  | separable hs =>
    refine ⟨0,(separable_zero hs).normalize ht,?_⟩
    rw [zero_div]
    exact .separable (Complex.nonneg_iff.mp hp.det_nonneg).1
  | @filtered F G s x y z f hf hg hz zy yx e path =>
    have hy := hz.trans zy
    have hx := hy.trans yx
    have hs := (history_upper path).2.2.1
    have t := core_trace_bound hf hg hs hx hy hz e
    have eq := congrArg Complex.re ht
    rw [trace_smul,Complex.smul_re,smul_eq_mul,Complex.one_re] at eq
    have hf0 : 0 ≤ f := nonneg_of_mul_nonneg_left (by rw [eq]; norm_num)
      (lt_of_lt_of_le zero_lt_one t)
    have hf1 : f ≤ 1 := by linarith only [eq,mul_le_mul_of_nonneg_left t hf0]
    refine ⟨f*s,((core_ensemble hf hg hs hx hy hz e).smul hf0).normalize ht,?_⟩
    rw [filtered_det hf hg]
    exact .filtered hf0 hf1 hz zy yx e path (by linarith)

/-- The last coordinate is an upper budget for negativity. -/
def costs : (Native × ℝ) →ₗ[ℝ] Output where
  toFun x := (ordered x.1,x.2,x.2/2)
  map_add' x y := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact add_div _ _ _
  map_smul' t x := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change t*x.2/2 = t*(x.2/2)
    ring

def tracked : Set Native :=
  Prod.fst '' (ensembles ∩ costs ⁻¹' closedConvexHull ℝ endpoints)

theorem tracked_compact : IsCompact tracked :=
  (ensembles_compact.inter_right
    (isClosed_closedConvexHull.preimage costs.continuous_of_finiteDimensional)).image
      continuous_fst

theorem tracked_convex : Convex ℝ tracked :=
  ((convex_convexHull ℝ pureGraph).inter (convex_closedConvexHull.linear_preimage costs)).linear_image
    (LinearMap.fst ℝ Native ℝ)

theorem regular_tracked : regular ⊆ tracked := by
  intro ρ h
  obtain ⟨c,e,a⟩ := normal_cost h
  refine ⟨(ρ,c),⟨e,subset_closedConvexHull ?_⟩,rfl⟩
  refine ⟨(ordered_pos _).mpr h.1,(ordered_trace ρ).trans h.2.1,subset_closure ?_⟩
  change Branch c (c/2) (ordered ρ).det.re
  rw [ordered,Matrix.det_reindex_self]
  exact a

theorem histories_neg {ρ} (h : ρ ∈ closedConvexHull ℝ regular) :
    2*nativeNeg ρ ≤ nativeConc ρ := by
  have t := closedConvexHull_min regular_tracked tracked_convex tracked_compact.isClosed h
  obtain ⟨⟨ρ,c⟩,⟨e,_⟩,rfl⟩ := t
  exact (ensemble_cost e).1

theorem histories_mixture {ρ} (h : ρ ∈ closedConvexHull ℝ regular) :
    Mixture (ordered ρ) (nativeConc ρ) (nativeNeg ρ) := by
  have t := closedConvexHull_min regular_tracked tracked_convex tracked_compact.isClosed h
  obtain ⟨⟨ρ,c⟩,⟨e,u⟩,rfl⟩ := t
  obtain ⟨a,b⟩ := ensemble_cost e
  exact ⟨c,c/2,u,b,by linarith only [a,b]⟩

end Mediation.Herald
