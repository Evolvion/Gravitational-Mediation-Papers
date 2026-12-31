import Mediation.KrylovBasis
import Mathlib.Analysis.Matrix.Normed

/-! Compactness removes the cyclicity requirement. Repeated coordinates,
unused branches and vanishing weights are all permitted, without inverses
of small Vandermonde determinants in any quantitative estimate. -/

noncomputable section
namespace Mediation.Krylov
open Matrix Finset Filter
open scoped Matrix ComplexConjugate Topology Matrix.Norms.Elementwise
set_option maxHeartbeats 2600000

variable {n : ℕ} {a : Points n} {v : Register n} {U : Op n}

theorem col_norm (h : Uᴴ * U = 1) (j : Idx n) : ∑ i, ‖U i j‖^2 = 1 := by
  have he := congrArg (fun M : Op n => M j j) h
  simpa only [mul_apply,conjTranspose_apply,Complex.star_def,mul_comm (conj _),
    Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_sum,
    Matrix.one_apply_eq,Complex.ofReal_eq_one] using he

theorem unit_bound (h : Uᴴ * U = 1) : U ∈ Metric.closedBall (0 : Op n) 1 := by
  rw [Metric.mem_closedBall,dist_zero_right,Matrix.norm_le_iff zero_le_one]
  intro i j
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow,← col_norm h j]
  exact single_le_sum (f:=fun i => ‖U i j‖^2) (fun _ _ => by positivity) (mem_univ _)

theorem adapted_limit {x : ℕ → Points n} {w : ℕ → Register n} {V : ℕ → Op n}
    (hx : Tendsto x atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 v))
    (hV : Tendsto V atTop (𝓝 U)) (h : ∀ᶠ i in atTop, Adapted (x i) (w i) (V i)) :
    Adapted a v U := by
  have adj : Tendsto (fun i => (V i)ᴴ) atTop (𝓝 Uᴴ) := hV.star
  refine ⟨?_,?_,?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (adj.mul hV) tendsto_const_nhds
      (h.mono fun _ hi => hi.unit)
  · intro j
    have hu := (continuous_id.matrix_elem j 0).continuousAt.tendsto.comp hV
    have hv := (EuclideanSpace.proj j).continuous.continuousAt.tendsto.comp hw
    exact tendsto_nhds_unique_of_eventuallyEq ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      hw.norm).mul hu) hv (h.mono fun _ hi => hi.first j)
  · intro j l hj
    have hd := continuous_id.matrix_diagonal.continuousAt.tendsto.comp hx
    have hu := (continuous_id.matrix_elem j l).continuousAt.tendsto.comp (adj.mul (hd.mul hV))
    exact tendsto_nhds_unique_of_eventuallyEq hu tendsto_const_nhds
      (h.mono fun _ hi => hi.shape j l hj)

theorem exists_adapted (a : Points n) (v : Register n) : ∃ U, Adapted a v U := by
  let t (m : ℕ) : ℂ := 1 / ((m:ℂ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hn (m : ℕ) : t m ≠ 0 := by
    have h : (m:ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
    exact one_div_ne_zero h
  let x (m : ℕ) (i : Idx n) := a i + t m * (i.val:ℂ)
  let w (m : ℕ) : Register n := WithLp.toLp 2 fun i => v i + t m
  have hx : Tendsto x atTop (𝓝 a) := tendsto_pi_nhds.mpr fun i => by
    simpa [x] using (ht.mul_const (i.val:ℂ)).const_add (a i)
  have hw : Tendsto w atTop (𝓝 v) := by
    have hh : Tendsto (fun m i => v i + t m) atTop (𝓝 v.ofLp) :=
      tendsto_pi_nhds.mpr fun i => by simpa using ht.const_add (v i)
    exact (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp hh
  have hi : ∀ᶠ m in atTop, Function.Injective (x m) := by
    change ∀ᶠ m in atTop, ∀ i j, x m i = x m j → i = j
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : a i = a j
    · filter_upwards with m
      intro h'
      unfold x at h'
      rw [h] at h'
      exact Fin.ext (by exact_mod_cast mul_left_cancel₀ (hn m) (add_left_cancel h'))
    have hh := ((tendsto_pi_nhds.mp hx i).sub (tendsto_pi_nhds.mp hx j)).eventually_ne
      (sub_ne_zero.mpr h)
    exact hh.mono fun _ hm e => (hm (sub_eq_zero.mpr e)).elim
  have hz : ∀ᶠ m in atTop, ∀ i, w m i ≠ 0 := by
    apply eventually_all.mpr
    intro i
    by_cases h : v i = 0
    · filter_upwards with m
      change v i + t m ≠ 0
      rw [h,zero_add]
      exact hn m
    have h' := ht.const_add (v i)
    rw [add_zero] at h'
    exact h'.eventually_ne h
  let V (m : ℕ) := frame (x m) (w m)
  obtain ⟨U,_,φ,hφ,hU⟩ := (isCompact_closedBall (0 : Op n) 1).tendsto_subseq
    (x:=V) (fun _ => unit_bound (frame_unit _ _))
  refine ⟨U,adapted_limit (hx.comp hφ.tendsto_atTop) (hw.comp hφ.tendsto_atTop) hU ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually hi,hφ.tendsto_atTop.eventually hz] with m h₁ h₂
  exact frame_adapted h₁ h₂

end Mediation.Krylov
