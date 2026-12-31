import Mediation.Compression

/-! The Rayleigh inequalities here quantify over every finite support.
The equivalence to the operator inequality uses density in ℓ². -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

open Mediation.Distance

theorem root_pos {s : ℝ} (hs : 2 < s) : 0 < root s := by
  have hd : 0 ≤ s^2-4 := by nlinarith
  exact half_pos (sub_pos.mpr ((Real.sqrt_lt hd (by linarith)).mpr (by linarith)))

theorem root_lt {s : ℝ} (hs : 2 < s) : root s < 1 := by
  have hd : 0 ≤ s^2-4 := by nlinarith
  have ht : s-2 < Real.sqrt (s^2-4) := by
    nlinarith [Real.sq_sqrt hd, Real.sqrt_nonneg (s^2-4)]
  unfold root
  linarith

def radius {s : ℝ} (hs : 2 < s) : Disk :=
  ⟨root s, by rw [abs_of_pos (root_pos hs)]; exact root_lt hs⟩

theorem inverse {s : ℝ} (hs : 2 < s) : spacing (radius hs) = s := by
  change root s + 1/root s = s
  have hh := root_pos hs
  have hd : 0 ≤ s^2-4 := by nlinarith
  field_simp
  unfold root
  nlinarith [Real.sq_sqrt hd]

def synth (T : Finset ℕ) (x : ℕ → ℝ) : Modes := ∑ i ∈ T, x i • e i

theorem synth_at (T : Finset ℕ) (x : ℕ → ℝ) (i : ℕ) :
    synth T x i = if i ∈ T then x i else 0 := by
  rw [← coordinate, synth, inner_sum]
  simp only [real_inner_smul_right, coordinate]
  simp [e, lp.single_apply, Pi.single_apply]

theorem synth_squares (T : Finset ℕ) (x : ℕ → ℝ) :
    ‖synth T x‖ ^ 2 = ∑ i ∈ T, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  unfold synth
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [real_inner_smul_left, coordinate]
  change x i * synth T x i = _
  rw [synth_at, ite_eq_left hi, sq]

theorem reconstruct (v : Modes) : Tendsto (fun T => synth T v) atTop (𝓝 v) := by
  have h : HasSum (fun i => v i • e i) v := by
    apply (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) v).congr_fun
    intro i
    simp [e, ← lp.single_smul]
  exact h

def energy (s : ℝ) (T : Finset ℕ) (x : ℕ → ℝ) :=
  ∑ i ∈ T, ∑ j ∈ T, pascal s i j * x i * x j

theorem pairing_eq {s : ℝ} (hs : 2 < s) (T : Finset ℕ) (x : ℕ → ℝ) :
    ⟪block 0 (radius hs) (synth T x), synth T x⟫_ℝ = energy s T x := by
  have ha : 0 < (radius hs).val := root_pos hs
  rw [synth, map_sum, sum_inner, energy]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, coordinate,
    axial ha, inverse]
  ring

def allowed (p : ℕ) (T : Finset ℕ) (x : ℕ → ℝ) :=
  ∀ i ∈ T, i < p → x i = 0

def tests (p : ℕ) (s b : ℝ) : Prop :=
  ∀ T x, allowed p T x → energy s T x ≤ b * ∑ i ∈ T, x i^2

theorem tests_iff (p : ℕ) {s : ℝ} (hs : 2 < s) (b : ℝ) :
    tests p s b ↔ bounded p (radius hs) b := by
  constructor
  · intro h x hx
    have h1 := reconstruct x
    have h2 := ((block 0 (radius hs)).continuous.tendsto x).comp h1
    apply le_of_tendsto_of_tendsto (h2.inner (𝕜 := ℝ) h1)
      (tendsto_const_nhds.mul (h1.norm.pow 2))
    apply Eventually.of_forall
    intro T
    simp only [Function.comp_apply, pairing_eq hs, synth_squares]
    exact h T x fun i _ hi => hx i hi
  · intro h T x hx
    rw [← pairing_eq hs, ← synth_squares]
    apply h
    intro i hi
    rw [synth_at]
    split
    · exact hx _ (by assumption) hi
    · rfl

end Mediation.Harmonic
