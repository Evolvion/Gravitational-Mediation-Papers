import Mediation.DipoleBarrier
import Mediation.ConeGap

/-! Flipping an entire degree preserves its zonal constraint. A
free partner can therefore test the *absolute* axial coordinates
against every output degree, including those absent in the input. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

def axialSlice (T : Finset ℕ) (X : Pattern) := synth T (fun i => |X i 0|)

theorem slice_pos (T : Finset ℕ) (X : Pattern) : positiveCone (axialSlice T X) := by
  intro i
  rw [axialSlice,synth_at]
  split
  · exact abs_nonneg _
  · exact le_rfl

theorem slice_norm {p : ℕ} {T : Finset ℕ} {X : Pattern} (hx : admissible p T X) :
    ‖axialSlice T X‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [axialSlice,synth_squares,one_pow]
  apply le_trans _ hx.2.2
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq_abs]
  linarith only [transverse_size X i, sq_nonneg ‖transverse X i‖]

theorem slice_low {p : ℕ} {T : Finset ℕ} {X : Pattern} (hx : admissible p T X) :
    vanishes p (axialSlice T X) := by
  intro i hi
  rw [axialSlice,synth_at]
  split
  · rw [hx.1 _ (by assumption) hi]
    simp
  · rfl

def face (T : Finset ℕ) (X : Pattern) (i : ℕ) : ℝ :=
  if i ∈ T then (if X i 0 < 0 then -1 else 1) else 0

def facing (T : Finset ℕ) (X : Pattern) : Pattern := fun i => face T X i • X i

theorem facing_at (T : Finset ℕ) (X : Pattern) (i : ℕ) :
    facing T X i 0 = axialSlice T X i := by
  rw [facing,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,face,axialSlice,synth_at]
  split
  · split
    · rw [abs_of_neg (by assumption),neg_one_mul]
    · rw [abs_of_nonneg (by linarith), one_mul]
  · rw [zero_mul]

theorem facing_fits {A : Axes} {a : Bool} {p : ℕ} {T U : Finset ℕ} {X : Pattern}
    (hx : fits A p a T X) (htu : T ⊆ U) : fits A p a U (facing T X) := by
  have hout (i : ℕ) (hi : i ∉ T) : facing T X i = 0 := by simp [facing,face,hi]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro l _ hl
    by_cases h : l ∈ T
    · simp [facing,hx.1.1 l h hl]
    · exact hout _ h
  · intro l _ n hn
    by_cases h : l ∈ T
    · rw [facing,lp.coeFn_smul,Pi.smul_apply,hx.1.2.1 _ h _ hn,smul_zero]
    · rw [hout _ h]; rfl
  · have hh : amplitude U (facing T X) = amplitude T X := by
      unfold amplitude
      rw [← Finset.sum_subset htu (f := fun i => ‖facing T X i‖^2)
        (fun i _ hi => by rw [hout _ hi,norm_zero]; norm_num)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [facing,face,ite_eq_left hi,norm_smul]
      split <;> simp
    rw [hh]
    exact hx.1.2.2
  · intro hm
    obtain ⟨Z,hZ,ho⟩ := hx.2 hm
    refine ⟨Z,hZ,?_⟩
    intro i _
    by_cases hi : i ∈ T
    · rw [facing,real_inner_smul_right,ho i hi,mul_zero]
    · rw [hout _ hi,inner_zero_right]

theorem synth_bound (T : Finset ℕ) (x : Modes) : ‖synth T x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num)
  intro i
  rw [synth_at]
  split <;> simp

theorem synth_large {T U : Finset ℕ} (h : T ⊆ U) (x : ℕ → ℝ) :
    synth U (synth T x) = synth T x := by
  apply lp.ext
  funext i
  rw [synth_at,synth_at]
  by_cases hi : i ∈ T
  · simp [hi,h hi]
  · simp [hi]

theorem synth_pair {s : ℝ} (hs : 2 < s) (T : Finset ℕ) (x y : ℕ → ℝ) :
    ⟪block 0 (radius hs) (synth T x), synth T y⟫_ℝ =
      ∑ i ∈ T, ∑ j ∈ T, pascal s i j * x i * y j := by
  rw [synth,synth,map_sum,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm,coordinate,
    axial (u := radius hs) (root_pos hs),inverse]
  ring

theorem slice_test {A : Axes} {a : Bool} {p : ℕ} {s : ℝ} (hs : 2 < s) {T : Finset ℕ}
    {X : Pattern} (hx : fits A p a T X) {y : Modes} (hy : vanishes p y) (hn : ‖y‖ ≤ 1) :
    ⟪compressed p (radius hs) (axialSlice T X),y⟫_ℝ ≤ correlation A p a false s := by
  rw [compressed_form, cutoff_fixed (slice_low hx.1), cutoff_fixed hy]
  apply le_of_tendsto ((tendsto_const_nhds (x := block 0 (radius hs) (axialSlice T X))).inner
    (𝕜 := ℝ) (reconstruct y))
  filter_upwards [eventually_ge_atTop T] with U hU
  have ha : allowed p U y := fun i _ hi => hy i hi
  have hb : ‖synth U y‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ((synth_bound U y).trans hn)
  have hc : fits A p false U (fun j => y j • e 0) := by
    have hh := stripe_fits A (a := false) (m := 0) (by simp) ha hb
    unfold stripe at hh
    simpa [raiseDegrees] using hh
  have hr := (le_abs_self _).trans (scored hs (facing_fits hx hU) hc)
  rw [scalar_row] at hr
  simp only [facing_at] at hr
  have he : synth U (axialSlice T X) = axialSlice T X := synth_large hU _
  rwa [← synth_pair hs U (axialSlice T X) y, he] at hr

theorem slice_image {A : Axes} {a : Bool} {p : ℕ} {s : ℝ} (hs : 2 < s)
    {T : Finset ℕ} {X : Pattern} (hx : fits A p a T X) :
    ‖compressed p (radius hs) (axialSlice T X)‖ ≤ correlation A p a false s := by
  let v := compressed p (radius hs) (axialSlice T X)
  change ‖v‖ ≤ _
  by_cases h : v = 0
  · rw [h,norm_zero]
    exact correlation_nonneg _ _ _ _ hs
  have hn := norm_pos_iff.mpr h
  have hv : vanishes p v := cutoff_vanishes _ _
  have hw : vanishes p (‖v‖⁻¹ • v) := by
    intro i hi
    rw [lp.coeFn_smul,Pi.smul_apply,hv i hi,smul_zero]
  have hw' : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have hi : ⟪v,‖v‖⁻¹ • v⟫_ℝ ≤ _ := slice_test hs hx hw hw'
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hn.ne'] at hi
  exact hi

theorem axial_cone {A : Axes} {p : ℕ} (hp : 0 < p) {s : ℝ} (hs : 2 < s) :
    ∃ c < correlation A p true false s, ∀ T X, fits A p true T X →
      energy s T (fun i => X i 0) ≤ c := by
  obtain ⟨c,hc,hh⟩ := cone_gap hs (correlation_pos A hp true false hs)
    (restriction_order A p hs).2
  refine ⟨c,hc,?_⟩
  intro T X hx
  have hi := hh _ (slice_pos T X) (slice_norm hx.1) (slice_image hs hx)
  rw [compressed_form,cutoff_fixed (slice_low hx.1),axialSlice,pairing_eq hs] at hi
  apply le_trans _ hi
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_of_pos (pascal_pos (by linarith : 0 < s) i j)]

end Mediation.Harmonic
