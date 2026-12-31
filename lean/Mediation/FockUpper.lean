import Mediation.ResponseEnvelope
import Mediation.FockBasis

/-! The fixed-choice upper bound from local response estimates alone.
The channels may vary with the squeezing and no competitive-score or
small-vacuum assumption is imposed on the input sequence. -/

noncomputable section
namespace Mediation.Fock
open scoped Topology
open Filter Mediation.Field
set_option maxHeartbeats 3200000
variable {k : ℕ} {ι : Type*} {L : Filter ι} {A B : ι → Channel} {q d x : ι → ℝ}

/-- The two local inputs used from the vacuum response lemma. Only
sequences with vacuum probability tending to zero require bounds. -/
def ResponseLaw (k : ℕ) (L : Filter ι) (A : ι → Channel) : Prop :=
  ∀ K ≤ L, Tendsto (fun i => vacuum (A i)) K (𝓝 0) →
    (∃ c : ι → ℝ, Tendsto c K (𝓝 1) ∧ ∀ᶠ i in K, responseCost k (A i) (c i)) ∧
    Tendsto (fun i => response (A i) 2) K (𝓝 0)

theorem competitive_vacuum (ha : ∀ i, VacuumBasis (A i)) (hq : ∀ᶠ i in L, 0 ≤ q i)
    (ht : Tendsto q L (𝓝 0)) (hs : ∀ᶠ i in L, 0 ≤ score (A i) (B i) (q i)) :
    Tendsto (fun i => vacuum (A i)) L (𝓝 0) ∧ Tendsto (fun i => vacuum (B i)) L (𝓝 0) := by
  have hh : ∀ᶠ i in L, vacuum (A i) + vacuum (B i) ≤ 24*q i := by
    filter_upwards [hq,hs,ht.eventually_le_const (by norm_num : (0:ℝ) < 1/4)]
      with i h1 h2 h3
    exact vacuum_small (A i) (B i) (ha i) h1 h3 h2
  have hb : Tendsto (fun i => 24*q i) L (𝓝 0) := by simpa using ht.const_mul 24
  constructor
  · apply squeeze_zero' (Eventually.of_forall (fun i => response_nonneg (A i) 0)) _ hb
    exact hh.mono fun i h => (le_add_of_nonneg_right (response_nonneg (B i) 0)).trans h
  · apply squeeze_zero' (Eventually.of_forall (fun i => response_nonneg (B i) 0)) _ hb
    exact hh.mono fun i h => (le_add_of_nonneg_left (response_nonneg (A i) 0)).trans h

theorem envelope_limit (k : ℕ) {u b : ι → ℝ} (hu : Tendsto u L (𝓝 1))
    (hb : Tendsto b L (𝓝 1)) :
    Tendsto (fun i => envelope k (u i) (b i)) L (𝓝 ((k+1:ℝ)/(k+2))) := by
  have ht := hu.div hb one_ne_zero
  rw [div_one] at ht
  have he := ((hb.mul_const (k+1:ℝ)).mul (ht.max_right.pow (k+2))).div_const (k+2:ℝ)
  simpa only [one_pow,one_mul,mul_one,envelope,inflation,Pi.div_apply] using he

theorem normalized_tail (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i)
    (root : ∀ i, x i^(k+1) = ((k+1).factorial:ℝ)*d i)
    (hu : Tendsto (fun i => q i / d i) L (𝓝 1)) (ht : Tendsto x L (𝓝 0))
    {z : ι → ℝ} (hz : Tendsto z L (𝓝 0)) :
    Tendsto (fun i => q i^2*z i / (d i*x i)) L (𝓝 0) := by
  have hh := ((((hu.pow 2).mul (ht.pow k)).div_const ((k+1).factorial:ℝ)).mul hz)
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards with i
  have h := hd i
  have g := hx i
  have he := root i
  rw [pow_succ] at he
  field_simp
  linear_combination q i ^ 2 * z i * he

theorem competitive_upper (ha : ∀ i, VacuumBasis (A i))
    (la : ResponseLaw k L A) (lb : ResponseLaw k L B)
    (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i)
    (root : ∀ i, x i^(k+1) = ((k+1).factorial:ℝ)*d i)
    (hu : Tendsto (fun i => q i / d i) L (𝓝 1)) (ht : Tendsto x L (𝓝 0))
    (hq : ∀ᶠ i in L, 0 ≤ q i) (hq0 : Tendsto q L (𝓝 0))
    (hs : ∀ᶠ i in L, 0 ≤ score (A i) (B i) (q i)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in L, score (A i) (B i) (q i) / (d i*x i) ≤ (k+1:ℝ)/(k+2)+ε := by
  obtain ⟨va,vb⟩ := competitive_vacuum ha hq hq0 hs
  obtain ⟨⟨c₁,h₁,g₁⟩,t₁⟩ := la L le_rfl va
  obtain ⟨⟨c₂,h₂,g₂⟩,t₂⟩ := lb L le_rfl vb
  have hg : Tendsto (fun i => charge (A i) (B i) (q i)) L (𝓝 1) := by
    simpa [charge] using ((hq0.const_sub 1).sub va).sub vb
  have hov : Tendsto (fun i => overlap (A i) (B i) 2) L (𝓝 0) := by
    simpa [overlap] using ((t₁.add va).mul (t₂.add vb)).sqrt
  have hz : Tendsto (fun i => overlap (A i) (B i) 2 + 16*q i) L (𝓝 0) := by
    simpa using hov.add (hq0.const_mul 16)
  have tail' := normalized_tail hd hx root hu ht hz
  have h1 := hg.div h₁ one_ne_zero
  have h2 := hg.div h₂ one_ne_zero
  rw [div_one] at h1 h2
  have hav := ((envelope_limit k hu h1).add (envelope_limit k hu h2)).div_const 2
  have htend := ((hq0.pow 2).const_sub 1).mul (hav.add tail')
  rw [zero_pow (by decide : 2 ≠ 0),sub_zero,one_mul,add_zero,add_self_div_two] at htend
  filter_upwards [htend.eventually_le_const (lt_add_of_pos_right _ he),hq,
    hq0.eventually_le_const (by norm_num : (0:ℝ)<1/4),h₁.eventually_const_lt zero_lt_one,
    h₂.eventually_const_lt zero_lt_one,hg.eventually_const_lt zero_lt_one,g₁,g₂]
    with i hi hq' hq'4 hc₁ hc₂ hp hA hB
  apply le_trans _ hi
  apply (div_le_div_of_nonneg_right
    (finite_envelope _ _ (ha i) hq' hq'4 (hd i) (hx i) (root i) hc₁ hc₂ hp hA hB)
    (mul_pos (hd i) (hx i)).le).trans_eq
  simp only [Pi.div_apply]
  have := hd i
  have := hx i
  field_simp


theorem upper (ha : ∀ i, VacuumBasis (A i))
    (la : ResponseLaw k L A) (lb : ResponseLaw k L B)
    (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i)
    (root : ∀ i, x i^(k+1) = ((k+1).factorial:ℝ)*d i)
    (hu : Tendsto (fun i => q i / d i) L (𝓝 1)) (ht : Tendsto x L (𝓝 0))
    (hq : ∀ᶠ i in L, 0 ≤ q i) (hq0 : Tendsto q L (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in L, score (A i) (B i) (q i) / (d i*x i) ≤ (k+1:ℝ)/(k+2)+ε := by
  let K := L ⊓ 𝓟 {i | 0 ≤ score (A i) (B i) (q i)}
  have hK : K ≤ L := inf_le_left
  have hs : ∀ᶠ i in K, 0 ≤ score (A i) (B i) (q i) :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  have hh := competitive_upper (L:=K) ha (fun T h => la T (h.trans hK))
    (fun T h => lb T (h.trans hK)) hd hx root (hu.mono_left hK) (ht.mono_left hK)
    (hq.filter_mono hK) (hq0.mono_left hK) hs he
  filter_upwards [eventually_inf_principal.mp hh] with i hi
  by_cases h : 0 ≤ score (A i) (B i) (q i)
  · exact hi h
  · exact (div_nonpos_of_nonpos_of_nonneg (not_le.mp h).le (mul_pos (hd i) (hx i)).le).trans
      (by positivity)

/-- The upper estimate for general output channels. Both local response
hypotheses cover arbitrary output bases. The optimizing basis can depend
on the entire sequence of channels. -/
theorem state_upper
    (la : ∀ U : ι → BasisChange, ResponseLaw k L (fun i => turn (A i) (U i)))
    (lb : ∀ V : ι → BasisChange, ResponseLaw k L (fun i => turn (B i) (V i)))
    (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i)
    (root : ∀ i, x i^(k+1) = ((k+1).factorial:ℝ)*d i)
    (hu : Tendsto (fun i => q i / d i) L (𝓝 1)) (ht : Tendsto x L (𝓝 0))
    (hq : ∀ᶠ i in L, 0 ≤ q i) (hq0 : Tendsto q L (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in L, excess (finalState (A i) (B i) (q i)) 1 / (d i*x i) ≤
      (k+1:ℝ)/(k+2)+ε := by
  choose U hU using fun i => diagonalize (A i)
  have hh := upper hU (la U) (lb (fun i => partner (U i))) hd hx root hu ht hq hq0 he
  filter_upwards [hh,hq,hq0.eventually_lt_const zero_lt_one] with i hi hq' hu'
  rw [score_eq _ _ hq' hu']
  simpa only [invariant_score] using hi

end Mediation.Fock
