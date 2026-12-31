import Mediation.Secular
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Operator.Extend

/-! Paper I, Sections 4.1 and 4.3. We work on actual real square-summable
sequences. The reproducing vectors are indexed just by the real interval.
Uniqueness of power series suffices for totality in every angular sector. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

abbrev Modes : Type := ℓ²(ℕ, ℝ)
abbrev Disk := {x : ℝ // |x| < 1}

def e (i : ℕ) : Modes := lp.single 2 i 1

@[simp] theorem coordinate (i : ℕ) (v : Modes) : ⟪e i, v⟫_ℝ = v i := by
  simp [e, lp.inner_single_left]

theorem dot (x y : Modes) : HasSum (fun i => x i * y i) ⟪x, y⟫_ℝ := by
  simpa only [Real.inner_apply] using (lp.hasSum_inner (𝕜 := ℝ) x y)

theorem squares (x : Modes) : HasSum (fun i => x i ^ 2) (‖x‖ ^ 2) := by
  simpa only [sq, real_inner_self_eq_norm_sq, pow_two] using (dot x x)

theorem of_squares {v : ℕ → ℝ} (h : Summable (fun i => v i ^ 2)) :
    Memℓp v 2 := by
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h

/-- Two series with the same values on the real unit interval agree coefficientwise. -/
theorem coefficients {a b : ℕ → ℝ}
    (h : ∀ t : Disk, ∃ l : ℝ, HasSum (fun n => t.val ^ n * a n) l ∧
      HasSum (fun n => t.val ^ n * b n) l) : a = b := by
  let f (z : ℝ) := ∑' n : ℕ, z ^ n * a n
  have ha : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with z hz
    obtain ⟨l,hl,_⟩ := h ⟨z, by simpa [Real.norm_eq_abs] using hz⟩
    simpa only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul] using
      hl.summable.hasSum
  have hb : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ b) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with z hz
    obtain ⟨l,hl,hr⟩ := h ⟨z, by simpa [Real.norm_eq_abs] using hz⟩
    simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, f]
    exact hl.tsum_eq.symm ▸ hr
  exact FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
    (ha.eq_formalMultilinearSeries hb)

def weight (k i : ℕ) : ℝ := Real.sqrt ((i+k).choose k : ℝ)

theorem weight_pos (k i : ℕ) : 0 < weight k i := by
  apply Real.sqrt_pos.mpr
  exact_mod_cast Nat.choose_pos (show k ≤ i+k by omega)

theorem weight_sq (k i : ℕ) : weight k i ^ 2 = ((i+k).choose k : ℝ) :=
  Real.sq_sqrt (by positivity)

@[simp] theorem weight_zero (i : ℕ) : weight 0 i = 1 := by simp [weight]

theorem mul_lt (t s : Disk) : |t.val * s.val| < 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) t.property.le).trans_lt s.property

theorem geometric (k : ℕ) (t s : Disk) :
    HasSum (fun n => weight k n * t.val ^ n * (weight k n * s.val ^ n))
      (1 / (1-t.val*s.val)^(k+1)) := by
  refine (hasSum_choose_mul_geometric_of_norm_lt_one k
    (by rw [Real.norm_eq_abs]; exact mul_lt t s)).congr_fun ?_
  intro n
  rw [← weight_sq, mul_pow]
  ring

def kernel (k : ℕ) (t : Disk) : Modes :=
  ⟨fun n => weight k n * t.val ^ n, of_squares (by
    simp only [sq]
    exact (geometric k t t).summable)⟩

@[simp] theorem kernel_apply (k : ℕ) (t : Disk) (n : ℕ) :
    kernel k t n = weight k n * t.val ^ n := rfl

theorem pairing (k : ℕ) (t s : Disk) :
    ⟪kernel k t, kernel k s⟫_ℝ = 1 / (1-t.val*s.val)^(k+1) :=
  (dot (kernel k t) (kernel k s)).unique (geometric k t s)

theorem evaluate (k : ℕ) (v : Modes) (t : Disk) :
    HasSum (fun n => t.val ^ n * (weight k n * v n)) ⟪kernel k t, v⟫_ℝ := by
  apply (dot (kernel k t) v).congr_fun
  intro i
  rw [kernel_apply]
  ring

theorem total (k : ℕ) {x y : Modes}
    (h : ∀ t, ⟪kernel k t, x⟫_ℝ = ⟪kernel k t, y⟫_ℝ) : x = y := by
  have hc : (fun i => weight k i * x i) = (fun i => weight k i * y i) := by
    apply coefficients
    intro t
    refine ⟨_, evaluate k x t, ?_⟩
    rw [h]
    exact evaluate k y t
  apply lp.ext
  funext i
  exact mul_left_cancel₀ (weight_pos k i).ne' (congrFun hc i)

theorem dense (k : ℕ) : DenseRange (Finsupp.linearCombination ℝ (kernel k)) := by
  let F := Finsupp.linearCombination ℝ (kernel k)
  rw [denseRange_iff_closure_range]
  change closure (LinearMap.range F : Set Modes) = Set.univ
  rw [← Submodule.topologicalClosure_coe]
  suffices (LinearMap.range F).topologicalClosure = ⊤ by rw [this]; rfl
  rw [Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro x hx
  apply total k
  intro t
  rw [inner_zero_right]
  apply (Submodule.mem_orthogonal _ _).mp hx
  exact ⟨Finsupp.single t 1, by simp [F]⟩

/-- Extending an identity of Gram kernels gives an isometry on all coefficients. -/
theorem gram_extension (k : ℕ) (v : Disk → Modes)
    (h : ∀ s t, ⟪v s, v t⟫_ℝ = ⟪kernel k s, kernel k t⟫_ℝ) :
    ∃ U : Modes →ₗᵢ[ℝ] Modes, ∀ t, U (kernel k t) = v t := by
  let G := Finsupp.linearCombination ℝ v
  let F := Finsupp.linearCombination ℝ (kernel k)
  have he (x : Disk →₀ ℝ) : ‖G x‖ = ‖F x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [G, F, Finsupp.linearCombination_apply, Finsupp.sum,
      sum_inner, inner_sum, real_inner_smul_right, real_inner_smul_left, h]
  refine ⟨G.extendOfIsometry (dense k) he, fun t => ?_⟩
  have hh := G.extendOfIsometry_eq (dense k) he (Finsupp.single t (1 : ℝ))
  simpa only [G, Finsupp.linearCombination_single, one_smul] using hh

theorem on_kernels (k : ℕ) (L R : Modes →L[ℝ] Modes)
    (h : ∀ t, L (kernel k t) = R (kernel k t)) (x : Modes) : L x = R x := by
  refine (dense k).induction_on (p := fun v => L v = R v) x
    (isClosed_eq L.continuous R.continuous) ?_
  intro v
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, h]

end Mediation.Harmonic
