import Mediation.Orientation

/-! A common azimuthal sector gives exact trial arrays. The sine
sector of order one is allowed even with a fixed vertical hinge. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

def raiseDegrees (m : ℕ) (T : Finset ℕ) := T.image (fun i => i + m)

def stripe (m : ℕ) (x : ℕ → ℝ) : Pattern := fun l => x (l-m) • e (2*m)

theorem stripe_at (m : ℕ) (x : ℕ → ℝ) (i : ℕ) : stripe m x (i+m) = x i • e (2*m) := by
  simp [stripe]

theorem stripe_angular (m : ℕ) (x : ℕ → ℝ) (i : ℕ) :
    angular (i+m) (stripe m x (i+m)) = (azimuth (i+m) m * x i) • e (2*m) := by
  rw [stripe_at]
  apply lp.ext
  funext n
  rw [angular_at, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_assoc]
  by_cases hn : n = 2*m
  · rw [hn,show order (2*m) = m by unfold order; omega]
  · simp [e, lp.single_apply, hn]

theorem raise_sum (m : ℕ) (T : Finset ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ raiseDegrees m T, f j = ∑ i ∈ T, f (i+m) := by
  rw [raiseDegrees, Finset.sum_image]
  exact fun _ _ _ _ h => Nat.add_right_cancel h

theorem stripe_size (m : ℕ) (T : Finset ℕ) (x : ℕ → ℝ) :
    amplitude (raiseDegrees m T) (stripe m x) = ‖synth T x‖^2 := by
  simp only [amplitude, raise_sum, stripe_at, norm_smul, e_norm, mul_one, Real.norm_eq_abs,
    sq_abs, synth_squares]

theorem stripe_value (m : ℕ) {s : ℝ} (hs : 2 < s) (T : Finset ℕ) (x : ℕ → ℝ) :
    interaction s (raiseDegrees m T) (stripe m x) (stripe m x) =
      ⟪block (2*m) (radius hs) (synth T x), synth T x⟫_ℝ := by
  rw [interaction, raise_sum, synth, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [raise_sum, map_smul, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [stripe_angular, stripe_angular, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, e_norm, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm, coordinate, angular_entries _ hs]
  ring

theorem stripe_fits {m p : ℕ} {a : Bool} (A : Axes) (hm : a = true → 0 < m)
    {T : Finset ℕ} {x : ℕ → ℝ} (hx : allowed p T x) (hn : ‖synth T x‖ ^ 2 ≤ 1) :
    fits A (p+m) a (raiseDegrees m T) (stripe m x) := by
  refine ⟨⟨?_,?_,by rwa [stripe_size]⟩,?_⟩
  · intro l hl hlt
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
    rw [stripe_at,hx _ hi (by omega),zero_smul]
  · intro l hl n hlt
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
    have hn' : n ≠ 2*m := by unfold order at hlt; omega
    rw [stripe_at,lp.coeFn_smul,Pi.smul_apply]
    simp [e,lp.single_apply,hn']
  · intro ha
    refine ⟨vertical,A.axis,?_⟩
    intro l hl
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
    change ⟪e 0,stripe m x (i+m)⟫_ℝ = 0
    rw [stripe_at, real_inner_smul_right, coordinate]
    have := hm ha
    simp [e,lp.single_apply,show 0 ≠ 2*m by omega]

theorem synth_scale (T : Finset ℕ) (x : ℕ → ℝ) (r : ℝ) :
    synth T (fun i => r * x i) = r • synth T x := by
  simp only [synth, Finset.smul_sum, smul_smul]

theorem finite_stripe_bound {m p : ℕ} {a b : Bool} (A : Axes)
    (ha : a = true → 0 < m) (hb : b = true → 0 < m) {s : ℝ} (hs : 2 < s)
    {T : Finset ℕ} {x : ℕ → ℝ} (hx : allowed p T x) :
    ⟪block (2*m) (radius hs) (synth T x), synth T x⟫_ℝ ≤
      correlation A (p+m) a b s * ‖synth T x‖ ^ 2 := by
  by_cases h : synth T x = 0
  · simp [h]
  let r := ‖synth T x‖⁻¹
  let y (i : ℕ) := r * x i
  have he : synth T y = r • synth T x := synth_scale T x r
  have hn := norm_pos_iff.mpr h
  have hy : allowed p T y := fun i hi hp => by simp [y, hx _ hi hp]
  have hu : ‖synth T y‖^2 ≤ 1 := by
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne', one_pow]
  have hh := (le_abs_self _).trans
    (scored hs (stripe_fits A ha hy hu) (stripe_fits A hb hy hu))
  rw [stripe_value m hs, he, map_smul, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← sq, show r^2 = (‖synth T x‖^2)⁻¹ by rw [← inv_pow]] at hh
  exact (inv_mul_le_iff₀ (pow_pos hn _)).mp hh |>.trans_eq (mul_comm _ _)

theorem sector_floor {m p : ℕ} {a b : Bool} (A : Axes)
    (ha : a = true → 0 < m) (hb : b = true → 0 < m) {s : ℝ} (hs : 2 < s) :
    Mediation.Distance.root s ^ (2*m+1+2*p) ≤ correlation A (p+m) a b s := by
  apply spectral_floor (2*m) p hs
  intro x hx
  have h1 := reconstruct x
  have h2 := ((block (2*m) (radius hs)).continuous.tendsto x).comp h1
  apply le_of_tendsto_of_tendsto (h2.inner (𝕜 := ℝ) h1)
    (tendsto_const_nhds.mul (h1.norm.pow 2))
  apply Eventually.of_forall
  intro T
  exact finite_stripe_bound A ha hb hs (T := T) (x := x) (fun i _ hi => hx i hi)

theorem free_pair (A : Axes) (p : ℕ) {s : ℝ} (hs : 2 < s) :
    correlation A p false false s = kappa p s := by
  apply le_antisymm (correlation_le _ _ _ _ hs)
  apply minimal
  intro T x hx
  have hh := finite_stripe_bound (m := 0) (a := false) (b := false) A (by simp) (by simp) hs hx
  simpa only [Nat.mul_zero, Nat.add_zero, pairing_eq hs, synth_squares] using hh

theorem hinge_floor (A : Axes) {p : ℕ} (hp : 0 < p) (a b : Bool) {s : ℝ} (hs : 2 < s) :
    Mediation.Distance.root s ^ (2*p+1) ≤ correlation A p a b s := by
  have h := sector_floor (p := p-1) (m := 1) (a := a) (b := b) A (by simp) (by simp) hs
  rwa [show p-1+1 = p by omega, show 2*1+1+2*(p-1) = 2*p+1 by omega] at h

end Mediation.Harmonic
