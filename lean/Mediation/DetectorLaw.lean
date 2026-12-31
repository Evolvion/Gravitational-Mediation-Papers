import Mediation.ClusterDetector

/-! Sharp vacuum response for an arbitrary fixed number of coordinates.
Every bound is uniform over locations, weights and decoder, including
coordinates diverging to infinity and supports of smaller cardinality. -/

noncomputable section
namespace Mediation.Krylov
open Filter Mediation.Fock
open scoped Topology
set_option maxHeartbeats 3200000

variable {ι : Type*} {L : Filter ι} {d v : ι → ℝ} {n : ℕ}

def benchmark (n k : ℕ) :=
  if k = 1 then (n.factorial:ℝ) else total k ^ n * (n.factorial:ℝ)

theorem local_limit (hn : 2 ≤ n) (k : ℕ) (hd : Tendsto d L (𝓝 0)) :
    Tendsto (fun i => localFactor n k (d i) 0 ^ n) L (𝓝 (benchmark n k)) := by
  by_cases hk : k = 1
  · simp only [localFactor,benchmark,hk,ite_true]
    exact sharp_limit hn hd tendsto_const_nhds
  simp only [localFactor,benchmark,hk,ite_false]
  have hh := (coarse_limit (show 0 < n by omega) hd
    (tendsto_const_nhds (x:=(0:ℝ))) k).pow n
  rw [zero_pow (by omega : n-1 ≠ 0),zero_add,mul_pow,leading_power (by omega)] at hh
  exact hh

theorem coarse_fixed (hn : 0 < n) (k : ℕ) (δ : ℝ) (hv : Tendsto v L (𝓝 0)) :
    Tendsto (fun i => coarse n k δ (v i)) L (𝓝 (coarse n k δ 0)) := by
  have hh := ((((scale_zero hn hv).pow (n-1)).add_const (leading n δ)).pow 2).const_mul
    (total k)
  have he : scale n 0 = 0 := by
    rw [scale,Real.sqrt_zero,Real.zero_rpow (by positivity)]
  simpa only [coarse,he] using hh

theorem sharp_fixed (hn : 0 < n) (δ : ℝ) (hv : Tendsto v L (𝓝 0)) :
    Tendsto (fun i => sharp n δ (v i)) L (𝓝 (sharp n δ 0)) := by
  have hh := (((((scale_zero hn hv).pow (n-1)).add_const
    (loss n δ * leading n δ)).pow 2).const_mul (total 1)).const_add (leading n δ ^ 2)
  have he : scale n 0 = 0 := by
    rw [scale,Real.sqrt_zero,Real.zero_rpow (by positivity)]
  simpa only [sharp,remainder,he] using hh

theorem factor_fixed (hn : 0 < n) (k : ℕ) (δ : ℝ)
    (hv : Tendsto v L (𝓝 0)) :
    Tendsto (fun i => factor n k δ (v i)) L (𝓝 (localFactor (n+1) k δ 0 ^ (n+1))) := by
  have hc : Tendsto (fun i => clusterCost n δ (v i)) L (𝓝 0) := by
    simpa [clusterCost] using hv.const_mul (price (n+1) δ ^ 2)
  have hs : Tendsto (fun i => separate n k δ (v i)) L (𝓝 0) := by
    have hh := (((((coarse_fixed hn k δ hc).const_mul ((n+2:ℝ)^2)).pow (n+1)).mul
      ((scale_zero hn hc).pow 2)).mul_const (price (n+1) δ ^ 2))
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul] at hh
    exact hh
  have hl : Tendsto (fun i => localFactor (n+1) k δ (v i)) L
      (𝓝 (localFactor (n+1) k δ 0)) := by
    by_cases h : k = 1
    · simpa only [localFactor,h,ite_true] using sharp_fixed (show 0 < n+1 by omega) δ hv
    simpa only [localFactor,h,ite_false] using coarse_fixed (show 0 < n+1 by omega) k δ hv
  have hp : 0 ≤ localFactor (n+1) k δ 0 := by
    have h₁ := total_nonneg k
    have h₂ := total_nonneg 1
    unfold localFactor sharp coarse
    split <;> positivity
  have hh := (hl.pow (n+1)).max hs
  rw [max_eq_left (pow_nonneg hp _)] at hh
  exact hh

theorem uniform_local (hn : 0 < n) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ A, Detector (n+1) A → vacuum A < η →
      response A k ^ (n+1) ≤ (benchmark (n+1) k + ε) * vacuum A := by
  have ht := (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hd : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left ht
  have hh := (local_limit (show 2 ≤ n+1 by omega) k hd).eventually_lt_const
    (lt_add_of_pos_right _ he)
  obtain ⟨δ,h₀,h₁,h₂,h₃⟩ :=
    ((eventually_mem_nhdsWithin.and ((small_limit n hd).and
      ((small_limit (n+1) hd).and hh)))).exists
  have hδ : 0 < δ := h₀
  have hb := (factor_fixed hn k δ (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0))).eventually_le_const h₃
  obtain ⟨η,hη,hhη⟩ := Metric.eventually_nhds_iff.mp hb
  refine ⟨η,hη,fun A hA hv => ?_⟩
  have h : 0 ≤ vacuum A := response_nonneg A 0
  exact (fixed_power hn hδ h₁ h₂ hA k).trans (mul_le_mul_of_nonneg_right
    (hhη (show dist (vacuum A) 0 < η by rw [Real.dist_eq,sub_zero,abs_of_nonneg h]; exact hv)) h)

end Mediation.Krylov
