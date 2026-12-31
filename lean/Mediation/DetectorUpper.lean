import Mediation.DetectorLaw

/-! The fixed-choice upper bound for channels with a displaced-number
representation in every output basis. The coefficient is uniform over
the channels, so the estimate also holds for their supremum. -/

noncomputable section
namespace Mediation.Krylov
open Filter Mediation.Fock Mediation.Field
open scoped Topology
set_option maxHeartbeats 2600000

variable {ι : Type*} {L : Filter ι} {A B : ι → Channel} {k : ℕ}

theorem detector_zero (ha : ∀ i, Detector (k+2) (A i))
    (hv : Tendsto (fun i => vacuum (A i)) L (𝓝 0)) (j : ℕ) :
    Tendsto (fun i => response (A i) j) L (𝓝 0) := by
  obtain ⟨η,hη,h⟩ := uniform_local (show 0 < k+1 by omega) j zero_lt_one
  have hh := hv.const_mul (benchmark (k+2) j + 1)
  rw [mul_zero] at hh
  have hp := squeeze_zero' (Eventually.of_forall fun i =>
    pow_nonneg (response_nonneg (A i) j) (k+2))
    ((hv.eventually_lt_const hη).mono fun i hi => h (A i) (ha i) hi) hh
  have hz := hp.rpow_const (Or.inr (by positivity : 0 ≤ ((k+2:ℕ):ℝ)⁻¹))
  rw [Real.zero_rpow (by positivity)] at hz
  exact hz.congr' (Eventually.of_forall fun i =>
    Real.pow_rpow_inv_natCast (response_nonneg _ _) (by omega))

def penalty (k : ℕ) (A : Channel) :=
  max 1 (response A 1 ^ (k+2) / ((k+2).factorial * vacuum A))

theorem penalty_cost {A : Channel} (ha : Detector (k+2) A) :
    responseCost k A (penalty k A) := by
  have he : 0 ≤ vacuum A := response_nonneg A 0
  rcases he.eq_or_lt with h|h
  · obtain ⟨η,hη,hh⟩ := uniform_local (show 0 < k+1 by omega) 1 zero_lt_one
    have hu := hh A ha (by rw [← h]; exact hη)
    rw [responseCost,← h,mul_zero]
    simpa only [← h,mul_zero] using hu
  rw [responseCost,mul_assoc]
  exact (div_le_iff₀ (by positivity)).mp (le_max_right _ _)

theorem detector_law (ha : ∀ i, Detector (k+2) (A i)) : ResponseLaw k L A := by
  intro K _ hv
  refine ⟨⟨fun i => penalty k (A i),?_,Eventually.of_forall fun i =>
    penalty_cost (ha i)⟩,detector_zero ha hv 2⟩
  apply tendsto_order.mpr
  constructor
  · exact fun _ h => Eventually.of_forall fun _ => h.trans_le (le_max_left _ _)
  intro b hb
  let f : ℝ := (k+2).factorial
  have hf : 0 < f := by unfold f; positivity
  have he : 0 < (b-1)*f/2 := by positivity
  obtain ⟨η,hη,hh⟩ := uniform_local (show 0 < k+1 by omega) 1 he
  filter_upwards [hv.eventually_lt_const hη] with i hi
  apply max_lt hb
  have hv' : 0 ≤ vacuum (A i) := response_nonneg _ _
  rcases hv'.eq_or_lt with h|h
  · rw [← h,mul_zero,div_zero]
    exact zero_lt_one.trans hb
  apply (div_lt_iff₀ (by positivity)).mpr
  apply (hh (A i) (ha i) hi).trans_lt
  rw [← mul_assoc,benchmark,ite_eq_left rfl]
  apply mul_lt_mul_of_pos_right _ h
  change f + (b-1)*f/2 < b*f
  nlinarith only [he]

def Controlled (n : ℕ) (A : Channel) : Prop :=
  ∀ U, Detector n (turn A U)

theorem detector_upper {q d x : ι → ℝ}
    (la : ∀ i, Controlled (k+2) (A i)) (lb : ∀ i, Controlled (k+2) (B i))
    (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i)
    (root : ∀ i, x i^(k+1) = ((k+1).factorial:ℝ)*d i)
    (hu : Tendsto (fun i => q i / d i) L (𝓝 1)) (ht : Tendsto x L (𝓝 0))
    (hq : ∀ᶠ i in L, 0 ≤ q i) (hq0 : Tendsto q L (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in L, excess (finalState (A i) (B i) (q i)) 1 / (d i*x i) ≤
      (k+1:ℝ)/(k+2)+ε :=
  state_upper (fun U => detector_law (fun i => la i (U i)))
    (fun V => detector_law (fun i => lb i (V i))) hd hx root hu ht hq hq0 he

end Mediation.Krylov
