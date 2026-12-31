import Mediation.DisplacementTransfer

/-! Matching lower and upper limits for the very same class of Fock
channels. The lower bound uses a single pair of conjugate experiments
and no mixing. The upper bound allows the closed convex hull. -/

noncomputable section
namespace Mediation.Displacement
open Filter Mediation.Krylov Mediation.Field Mediation.Fock
open scoped Topology Matrix
set_option maxHeartbeats 3200000

def trialChannel (k : ℕ) (d : ℝ) := ringChannel k (profile k d)

def floorRatio (k : ℕ) (d : ℝ) :=
  (1-squeeze d ^ 2) * (-((1-profile k d)⁻¹/(k+2:ℝ)) +
    (squeeze d / d)*‖transfer k (profile k d)‖^2 -
    squeeze d ^ 2 * (response (trialChannel k d) 1 + 16*squeeze d)/(d*profile k d))

theorem floor_feasible (k : ℕ) {d : ℝ} (hd : 0 < d) (hx : profile k d < 1)
    (hq : 0 ≤ squeeze d) (hu : squeeze d ≤ 1/4) :
    ∃ Y ∈ outputs (k+2) d, floorRatio k d ≤ excess Y 1 / (d*profile k d) := by
  obtain ⟨B,hB,h⟩ := exists_partner (locations k (profile k d)) (uniform (k+2))
    (uniform_norm _) (ring_decoder k)
  let A := trialChannel k d
  have ha : Conjugates A B := h
  refine ⟨finalState A B (squeeze d),⟨A,B,ring_implemented k _,hB,rfl⟩,?_⟩
  have hp := profile_pos k hd
  apply (le_div_iff₀ (mul_pos hd hp)).mpr
  apply le_trans _ (mirror_lower ha hq hu)
  have he : ‖A.block 1 0 1 0‖^2 = profile k d * ‖transfer k (profile k d)‖^2 :=
    transfer_norm k hp.le
  rw [floorRatio,he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by nlinarith : 0 ≤ 1 - squeeze d ^ 2)
  rw [sub_mul,div_mul_cancel₀ _ (mul_pos hd hp).ne',add_mul]
  apply sub_le_sub_right
  apply add_le_add
  · rw [neg_mul,mul_comm]
    exact neg_le_neg (vacuum_profile k hp hx (profile_power k hd))
  · exact le_of_eq (by field_simp)

variable {ι : Type*} {L : Filter ι} {d : ι → ℝ}

theorem floor_limit (k : ℕ) (hd : ∀ i, 0 < d i) (ht : Tendsto d L (𝓝 0)) :
    Tendsto (fun i => floorRatio k (d i)) L (𝓝 (target k)) := by
  have hx := profile_limit k ht
  have hq : Tendsto (fun i => squeeze (d i)) L (𝓝 0) := by
    have hh := ht.div (ht.const_sub 1) (by norm_num)
    rw [zero_div] at hh
    exact hh
  have hu : Tendsto (fun i => squeeze (d i) / d i) L (𝓝 1) := by
    have hh := (ht.const_sub 1).inv₀ (by norm_num)
    rw [sub_zero,inv_one] at hh
    apply hh.congr'
    filter_upwards with i
    have := hd i
    rw [squeeze]
    field_simp
  have hv : Tendsto (fun i => vacuum (trialChannel k (d i))) L (𝓝 0) := by
    have hh := (ht.mul hx).mul (((hx.const_sub 1).inv₀ (by norm_num)).div_const (k+2:ℝ))
    rw [zero_mul,zero_mul] at hh
    apply squeeze_zero' (Eventually.of_forall fun i => response_nonneg (trialChannel k (d i)) 0)
      _ hh
    exact (hx.eventually_lt_const zero_lt_one).mono fun i hi =>
      vacuum_profile k (profile_pos k (hd i)) hi (profile_power k (hd i))
  have hs : Tendsto (fun i => response (trialChannel k (d i)) 1) L (𝓝 0) := by
    have hh (i : ι) : Controlled (k+2) (trialChannel k (d i)) :=
      implemented_controlled (ring_implemented _ _)
    have he (A : Channel) : turn A 1 = A := by
      apply (Channel.mk.injEq _ _ _ _ _ _).mpr
      funext i j
      change ((1:Sq Bit)ᴴ * A.block i j * 1) = _
      rw [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
    apply detector_zero (k:=k) _ hv
    intro i
    simpa only [he] using hh i 1
  have hz := hs.add (hq.const_mul 16)
  rw [mul_zero,add_zero] at hz
  have ht' := normalized_tail hd (fun i => profile_pos k (hd i))
    (fun i => profile_power k (hd i)) hu hx hz
  have hg := ((transfer_continuous k).continuousAt.tendsto.comp hx).norm.pow 2
  have hf := ((hq.pow 2).const_sub 1).mul (((((hx.const_sub 1).inv₀ (by norm_num)).div_const
    (k+2:ℝ)).neg.add (hu.mul hg)).sub ht')
  rw [transfer_zero,norm_neg,norm_one,one_pow,mul_one,zero_pow (by decide : 2 ≠ 0),
    sub_zero,one_mul,sub_zero,inv_one] at hf
  have he : -(1/(k+2:ℝ)) + 1 = target k := by unfold target; field_simp; ring
  rw [he] at hf
  exact hf


theorem best_lower (k : ℕ) (hd : ∀ i, 0 < d i) (ht : Tendsto d L (𝓝 0)) :
    ∀ᶠ i in L, floorRatio k (d i) ≤ best k (d i) / (d i*profile k (d i)) := by
  obtain ⟨η,hη,hh⟩ := mixture_upper k zero_lt_one
  filter_upwards [ht.eventually_lt_const hη,ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/5),
    (profile_limit k ht).eventually_lt_const zero_lt_one] with i hi hu hx
  have hp := hd i
  have h₀ : 0 ≤ squeeze (d i) := div_nonneg hp.le (by linarith)
  have h₁ : squeeze (d i) ≤ 1/4 :=
    (div_le_iff₀ (by linarith : 0 < 1-d i)).mpr (by linarith)
  obtain ⟨Y,hY,hy⟩ := floor_feasible k hp hx h₀ h₁
  apply hy.trans
  apply div_le_div_of_nonneg_right _ (mul_pos hp (profile_pos k hp)).le
  apply le_csSup
  · refine ⟨(target k+1)*(d i*profile k (d i)),?_⟩
    rintro z ⟨Z,hZ,rfl⟩
    exact hh (d i) hp hi Z hZ
  · exact ⟨Y,subset_closure (subset_convexHull ℝ _ hY),rfl⟩

theorem optimum (k : ℕ) (hd : ∀ i, 0 < d i) (ht : Tendsto d L (𝓝 0)) :
    Tendsto (fun i => best k (d i) / (d i*profile k (d i))) L (𝓝 (target k)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [(floor_limit k hd ht).eventually_const_lt hb,best_lower k hd ht]
      with i hi hh
    exact hi.trans_le hh
  intro b hb
  obtain ⟨η,hη,hh⟩ := supremum_upper k (show 0 < (b-target k)/2 by linarith)
  exact (ht.eventually_lt_const hη).mono fun i hi =>
    (hh (d i) (hd i) hi).trans_lt (by linarith)

/-- The exact fixed-N coefficient for the squeezed-vacuum problem.
The parameter k counts branches beyond three. -/
theorem fixed_choices (k : ℕ) :
    Tendsto (fun d => best k d / (d*profile k d)) (𝓝[>] 0) (𝓝 ((k+1:ℝ)/(k+2))) := by
  let d (x : ℝ) := if 0 < x then x else 1
  have hd (x) : 0 < d x := by unfold d; split <;> first | assumption | norm_num
  have he : d =ᶠ[𝓝[>] 0] id := eventually_mem_nhdsWithin.mono fun _ h => ite_eq_left h
  have ht : Tendsto d (𝓝[>] 0) (𝓝 0) := (tendsto_id.mono_left nhdsWithin_le_nhds).congr' he.symm
  apply (optimum k hd ht).congr'
  exact he.mono fun _ hi => congrArg (fun x => best k x / (x*profile k x)) hi

end Mediation.Displacement
