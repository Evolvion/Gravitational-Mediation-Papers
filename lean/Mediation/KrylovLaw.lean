import Mediation.KrylovResponse

/-! Sharp asymptotic response and the resulting Bell score for coalescing
coordinates. The environment and both decoders may vary along the filter. -/

noncomputable section
namespace Mediation.Krylov
open Matrix Filter Mediation.Fock Mediation.Field
open scoped Matrix Topology
set_option maxHeartbeats 2600000

def Realized (n : ℕ) (δ : ℝ) (A : Channel) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E)
    (T : Op n) (D : Idx n → E), Form T δ ∧ (∀ i, ‖D i‖ ≤ 1) ∧ Hits A (word D T)

variable {n k : ℕ} {ι : Type*} {L : Filter ι} {δ : ι → ℝ} {A B : ι → Channel}

theorem finite_local {A : Channel} {δ : ℝ} (hn : 0 < n) (hδ : smallRadius n δ)
    (ha : Realized n δ A) :
    response A 1 ^ n ≤ sharp n δ (vacuum A) ^ n * vacuum A ∧
    ∀ j, response A j ≤ coarse n j δ (vacuum A) * scale n (vacuum A)^2 := by
  obtain ⟨E,E₁,E₂,T,D,H,hD,h⟩ := ha
  exact ⟨power_bound hn H hδ h hD,coarse_bound hn H hδ h hD⟩

theorem sharp_limit {v : ι → ℝ} (hn : 2 ≤ n) (hd : Tendsto δ L (𝓝 0))
    (hv : Tendsto v L (𝓝 0)) :
    Tendsto (fun i => sharp n (δ i) (v i) ^ n) L (𝓝 (n.factorial:ℝ)) := by
  have hh := leading_limit n hd
  have hz := (scale_zero (show 0 < n by omega) hv).pow (n-1)
  have he := ((hh.pow 2).add (((hz.add ((hd.const_mul (n+1:ℝ)).mul hh)).pow 2).const_mul
    (total 1))).pow n
  rw [zero_pow (by omega : n-1 ≠ 0),mul_zero,zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,add_zero,leading_power (by omega)] at he
  exact he

theorem coarse_limit {v : ι → ℝ} (hn : 0 < n) (hd : Tendsto δ L (𝓝 0))
    (hv : Tendsto v L (𝓝 0)) (j : ℕ) :
    Tendsto (fun i => coarse n j (δ i) (v i)) L
      (𝓝 (total j * ((0:ℝ)^(n-1) + leading n 0)^2)) :=
  ((((scale_zero hn hv).pow (n-1)).add (leading_limit n hd)).pow 2).const_mul _

theorem all_levels (hn : 0 < n) (hd : Tendsto δ L (𝓝 0))
    (ha : ∀ᶠ i in L, Realized n (δ i) (A i))
    (hv : Tendsto (fun i => vacuum (A i)) L (𝓝 0)) (j : ℕ) :
    Tendsto (fun i => response (A i) j) L (𝓝 0) := by
  have ht := (coarse_limit hn hd hv j).mul ((scale_zero hn hv).pow 2)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun i => response_nonneg (A i) j) _ ht
  filter_upwards [ha,small_limit n hd] with i hi hδ
  exact (finite_local hn hδ hi).2 j

theorem sharp_law (hd : Tendsto δ L (𝓝 0))
    (ha : ∀ᶠ i in L, Realized (k+2) (δ i) (A i)) :
    ResponseLaw k L A := by
  intro K hK hv
  have hd' := hd.mono_left hK
  have ha' := ha.filter_mono hK
  refine ⟨?_,all_levels (by omega) hd' ha' hv 2⟩
  let c (i : ι) := sharp (k+2) (δ i) (vacuum (A i)) ^ (k+2) / ((k+2).factorial:ℝ)
  have hf : 0 < ((k+2).factorial:ℝ) := by positivity
  refine ⟨c,?_,?_⟩
  · have hh := (sharp_limit (show 2 ≤ k+2 by omega) hd' hv).div_const ((k+2).factorial:ℝ)
    rw [div_self hf.ne'] at hh
    exact hh
  filter_upwards [ha',small_limit (k+2) hd'] with i hi hδ
  unfold responseCost c
  rw [div_mul_cancel₀ _ hf.ne']
  exact (finite_local (by omega) hδ hi).1

def Coalescing (n : ℕ) (L : Filter ι) (A : ι → Channel) :=
  ∀ U : ι → BasisChange, ∃ d : ι → ℝ, Tendsto d L (𝓝 0) ∧
    ∀ᶠ i in L, Realized n (d i) (turn (A i) (U i))

theorem coalescing_upper {q d x : ι → ℝ}
    (la : Coalescing (k+2) L A) (lb : Coalescing (k+2) L B)
    (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i)
    (root : ∀ i, x i^(k+1) = ((k+1).factorial:ℝ)*d i)
    (hu : Tendsto (fun i => q i / d i) L (𝓝 1)) (ht : Tendsto x L (𝓝 0))
    (hq : ∀ᶠ i in L, 0 ≤ q i) (hq0 : Tendsto q L (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in L, excess (finalState (A i) (B i) (q i)) 1 / (d i*x i) ≤
      (k+1:ℝ)/(k+2)+ε := by
  apply state_upper _ _ hd hx root hu ht hq hq0 he
  · intro U
    obtain ⟨d,h,h'⟩ := la U
    exact sharp_law h h'
  · intro V
    obtain ⟨d,h,h'⟩ := lb V
    exact sharp_law h h'

end Mediation.Krylov
