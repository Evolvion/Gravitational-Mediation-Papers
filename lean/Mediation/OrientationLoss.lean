import Mediation.Multipoles

/-! A uniform gap at every separation, including when both the
axes and finite degrees vary along an optimizing sequence. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

theorem damp_synth {a : ℕ → ℝ} (ha : Contracts a) (T : Finset ℕ) (x : ℕ → ℝ) :
    damp ha (synth T x) = synth T (fun i => a i * x i) := by
  apply lp.ext
  funext i
  rw [damp_at, synth_at, synth_at]
  split <;> simp

theorem finite_damped {p : ℕ} {s : ℝ} (hs : 2 < s) {a : ℕ → ℝ} (ha : Contracts a)
    {T : Finset ℕ} {x : ℕ → ℝ} (hx : allowed p T x) :
    energy s T (fun i => a i * x i) ≤ ‖damped p (radius hs) ha‖ * ∑ i ∈ T, x i ^ 2 := by
  have h : vanishes p (damp ha (synth T x)) := by
    intro i hi
    rw [damp_at, synth_at]
    split
    · rw [hx i (by assumption) hi, mul_zero]
    · rw [mul_zero]
  have hb := norm_bound (damped p (radius hs) ha) (synth T x)
  rw [damped_form, compressed_form, cutoff_fixed h, damp_synth, pairing_eq hs, synth_squares] at hb
  exact hb

def ceiling22 (p : ℕ) {s : ℝ} (hs : 2 < s) :=
  max ‖damped p (radius hs) (pinch_unit p p)‖ ‖damped p (radius hs) (pinch_unit p (p+1))‖

theorem below_free (p : ℕ) {s : ℝ} (hs : 2 < s) : ceiling22 p hs < kappa p s := by
  apply max_lt
  · exact strict_loss hs _ le_rfl (pinch_strict p p)
  · exact strict_loss hs _ (Nat.le_succ p) (pinch_strict p (p+1))

theorem restricted_bound {p : ℕ} {s : ℝ} (hs : 2 < s) {T : Finset ℕ} {X : Pattern}
    (hx : admissible p T X) {Z : Zonal} (ho : orthogonal T X Z) :
    interaction s T X X ≤ ceiling22 p hs := by
  obtain ⟨i,hi,he⟩ := one_degree Z p
  have hb : allowed p T (fun j => ‖X j‖) :=
    fun j hj hp => norm_eq_zero.mpr (hx.1 j hj hp)
  have hc : ‖damped p (radius hs) (pinch_unit p i)‖ ≤ ceiling22 p hs := by
    rcases hi with rfl|rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  apply (envelope hs (y := fun j => pinch p i j * ‖X j‖)
    (fun j hj => he _ _ (ho j hj))).trans
  exact (finite_damped hs (pinch_unit p i) hb).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hx.2.2).trans hc)

theorem one_restricted {p : ℕ} {s : ℝ} (hs : 2 < s) {T : Finset ℕ} {X Y : Pattern}
    (hx : admissible p T X) (hy : admissible p T Y) {Z : Zonal} (ho : orthogonal T X Z) :
    |interaction s T X Y| ≤ (ceiling22 p hs + kappa p s)/2 :=
  (interaction_mean hs T X Y).trans
    (by linarith only [restricted_bound hs hx ho, score_bound hs hy])

/-- The gap is uniform over all cuts, tilts and unrestricted partners. -/
theorem orientation_gap (p : ℕ) {s : ℝ} (hs : 2 < s) :
    ∃ δ > 0, ∀ T X Y Z, admissible p T X → admissible p T Y → orthogonal T X Z →
      |interaction s T X Y| ≤ kappa p s - δ := by
  refine ⟨(kappa p s - ceiling22 p hs)/2, half_pos (sub_pos.mpr (below_free p hs)), ?_⟩
  intro T X Y Z hx hy ho
  linarith only [one_restricted hs hx hy ho]

end Mediation.Harmonic
