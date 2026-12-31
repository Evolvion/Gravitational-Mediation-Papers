import Mediation.Horizontal
import Mediation.Homogeneous

/-! A horizontal pair of restrictions strictly beats the entire
nonaxial subspace. Lift the order-one multiplier with a smaller norm
and pass to the limit at a compact maximizer. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

def cost (Z : Zonal) (l : ℕ) := ‖horizontalTrial Z l‖

theorem cost_lt {Z : Zonal} (hz : Horizontal Z) (l : ℕ) : |cost Z l| < 1 := by
  rw [cost,abs_of_nonneg (norm_nonneg _)]
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [one_pow]; exact horizontal_size hz _)

theorem cost_contracts {Z : Zonal} (hz : Horizontal Z) : Contracts (cost Z) :=
  fun i => (cost_lt hz i).le

theorem horizontal_eligible {Z : Zonal} (hz : Horizontal Z) {A : Axes} (hZ : Z ∈ A.choices)
    {p : ℕ} {T : Finset ℕ} {x : ℕ → ℝ} (hx : allowed p T x) :
    eligible A p true T (fun i => x i • horizontalTrial Z i) := by
  constructor
  · intro l hl hp
    rw [hx l hl hp, zero_smul]
  · intro i _ j hj
    rw [lp.coeFn_smul, Pi.smul_apply,horizontal_support hz hj,smul_zero]
  · intro _
    refine ⟨Z,hZ,?_⟩
    intro l _
    rw [real_inner_smul_right,horizontalTrial,real_inner_smul_right,offZonal_orth,mul_zero,mul_zero]

theorem finite_horizontal {Z : Zonal} (hz : Horizontal Z) {A : Axes} (hZ : Z ∈ A.choices)
    {p : ℕ} {s : ℝ} (hs : 2 < s) {T : Finset ℕ} {x : ℕ → ℝ} (hx : allowed p T x) :
    ⟪block 0 (radius hs) (damp dipole_contracts (synth T x)),damp dipole_contracts (synth T x)⟫_ℝ
      ≤ correlation A p true true s * ‖damp (cost_contracts hz) (synth T x)‖^2 := by
  let X : Pattern := fun i => x i • horizontalTrial Z i
  have he : (fun i => X i 0) = fun i => dipole i * x i := by
    funext i
    simp only [X,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,horizontal_at hz,mul_comm]
  have hn : amplitude T X = ‖damp (cost_contracts hz) (synth T x)‖^2 := by
    rw [damp_synth,synth_squares,amplitude]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [X,cost,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_comm]
  rw [damp_synth,pairing_eq hs,← he,← hn]
  have h := identical hs (horizontal_eligible hz hZ hx)
  change interaction s T X X ≤ _ * amplitude T X at h
  rw [split_value] at h
  exact le_trans (le_add_of_nonneg_right (interaction_pos hs _ _)) h

theorem horizontal_bound {Z : Zonal} (hz : Horizontal Z) {A : Axes} (hZ : Z ∈ A.choices)
    {p : ℕ} {s : ℝ} (hs : 2 < s) {x : Modes} (hx : vanishes p x) :
    ⟪block 0 (radius hs) (damp dipole_contracts x),damp dipole_contracts x⟫_ℝ ≤
      correlation A p true true s * ‖damp (cost_contracts hz) x‖^2 := by
  have h0 := reconstruct x
  have h1 := ((damp dipole_contracts).continuous.tendsto x).comp h0
  have h2 := ((block 0 (radius hs)).continuous.tendsto _).comp h1
  have h3 := ((damp (cost_contracts hz)).continuous.tendsto x).comp h0
  apply le_of_tendsto_of_tendsto (h2.inner (𝕜 := ℝ) h1)
    (tendsto_const_nhds.mul (h3.norm.pow 2))
  apply Eventually.of_forall
  intro T
  exact finite_horizontal hz hZ hs (T := T) (x := x) (p := p) (fun i _ hi => hx i hi)

theorem commute_cutoff {a : ℕ → ℝ} (ha : Contracts a) (p : ℕ) (x : Modes) :
    cutoff p (damp ha x) = damp ha (cutoff p x) := by
  apply lp.ext
  funext i
  rw [cutoff_at,damp_at,damp_at,cutoff_at]
  split <;> simp

theorem dipole_barrier {A : Axes} (hor : hasHorizontal A) {p : ℕ} (hp : 0 < p)
    {s : ℝ} (hs : 2 < s) : dipoleNorm p (radius hs) < correlation A p true true s := by
  obtain ⟨Z,hZ,hz⟩ := hor
  have hk := correlation_pos A hp true true hs
  by_contra! h
  obtain ⟨x,hx,he⟩ := damped_peak p hs dipole_contracts (hk.trans_le h)
  have he' := congrArg (fun y : Modes => ⟪y,x⟫_ℝ) he
  simp only [damped_form,compressed_form,commute_cutoff,real_inner_smul_left,
    real_inner_self_eq_norm_sq] at he'
  have hb := horizontal_bound hz hZ hs (cutoff_vanishes p x)
  rw [he'] at hb
  have h1 := le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right h (sq_nonneg ‖x‖)).trans hb) hk
  by_cases hx' : cutoff p x = 0
  · rw [hx',map_zero,norm_zero] at h1
    linarith [pow_pos (norm_pos_iff.mpr hx) 2]
  obtain ⟨i,hi⟩ := modes_ne hx'
  exact (norm_loss (cost_contracts hz) (cost_lt hz i) hi).not_ge
    ((pow_le_pow_left₀ (norm_nonneg _) (cutoff_norm p x) 2).trans h1)

end Mediation.Harmonic
