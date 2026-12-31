import Mediation.ZonalGap

/-! The full interaction of finite harmonic arrays. The formula sums
the actual factorial-weighted azimuthal blocks, with no truncation
imposed in any of the suprema. Finite arrays are padded by zeros. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

abbrev Pattern := ℕ → Modes

def interaction (s : ℝ) (T : Finset ℕ) (X Y : Pattern) : ℝ :=
  ∑ i ∈ T, ∑ j ∈ T, pascal s i j * ⟪angular i (X i),angular j (Y j)⟫_ℝ

def amplitude (T : Finset ℕ) (X : Pattern) := ∑ i ∈ T, ‖X i‖ ^ 2

def admissible (p : ℕ) (T : Finset ℕ) (X : Pattern) :=
  (∀ i ∈ T, i < p → X i = 0) ∧ (∀ i ∈ T, ∀ n, i < order n → X i n = 0) ∧
  amplitude T X ≤ 1

def orthogonal (T : Finset ℕ) (X : Pattern) (Z : Zonal) :=
  ∀ i ∈ T, ⟪Z.z i,X i⟫_ℝ = 0

def component (X : Pattern) (n i : ℕ) := angular i (X i) n

theorem interaction_series (s : ℝ) (T : Finset ℕ) (X : Pattern) :
    HasSum (fun n => energy s T (component X n)) (interaction s T X X) := by
  let f (i j n : ℕ) := pascal s i j * component X n i * component X n j
  have hh (i j : ℕ) : HasSum (f i j)
      (pascal s i j * ⟪angular i (X i),angular j (X j)⟫_ℝ) := by
    refine ((dot _ _).mul_left _).congr_fun fun n => ?_
    simp only [f, component, mul_assoc]
  have hh' (i : ℕ) := hasSum_sum (s := T) (f := f i) fun j _ => hh i j
  exact hasSum_sum (s := T) (f := fun i n => ∑ j ∈ T, f i j n) fun i _ => hh' i

theorem interaction_pos {s : ℝ} (hs : 2 < s) (T : Finset ℕ) (X : Pattern) :
    0 ≤ interaction s T X X := by
  apply (interaction_series s T X).nonneg
  intro i
  rw [← pairing_eq hs]
  exact nonnegative _ (root_pos hs).le _

theorem interaction_comm (s : ℝ) (T : Finset ℕ) (X Y : Pattern) :
    interaction s T X Y = interaction s T Y X := by
  rw [interaction, interaction, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm, pascal, pascal, Nat.add_comm j i, Nat.choose_symm_add]

theorem interaction_add (s : ℝ) (T : Finset ℕ) (X Y W : Pattern) :
    interaction s T X (Y + W) = interaction s T X Y + interaction s T X W := by
  simp only [interaction, Pi.add_apply, map_add, inner_add_right, mul_add, Finset.sum_add_distrib]

theorem interaction_sub (s : ℝ) (T : Finset ℕ) (X Y W : Pattern) :
    interaction s T X (Y - W) = interaction s T X Y - interaction s T X W := by
  simp only [interaction, Pi.sub_apply, map_sub, inner_sub_right, mul_sub, Finset.sum_sub_distrib]

theorem interaction_mean {s : ℝ} (hs : 2 < s) (T : Finset ℕ) (X Y : Pattern) :
    |interaction s T X Y| ≤ (interaction s T X X + interaction s T Y Y)/2 := by
  have hh := interaction_pos hs T (X+Y)
  have he := interaction_pos hs T (X-Y)
  rw [interaction_add, interaction_comm s T (X+Y) X, interaction_comm s T (X+Y) Y,
    interaction_add, interaction_add, interaction_comm s T Y X] at hh
  rw [interaction_sub, interaction_comm s T (X-Y) X, interaction_comm s T (X-Y) Y,
    interaction_sub, interaction_sub, interaction_comm s T Y X] at he
  exact abs_le.mpr ⟨by linarith only [hh],by linarith only [he]⟩

theorem envelope {s : ℝ} (hs : 2 < s) {T : Finset ℕ} {X : Pattern} {y : ℕ → ℝ}
    (hy : ∀ i ∈ T, ‖angular i (X i)‖ ≤ y i) : interaction s T X X ≤ energy s T y := by
  unfold interaction energy
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pascal_pos (by linarith) _ _).le
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul (hy i hi) (hy j hj) (norm_nonneg _) ((norm_nonneg _).trans (hy i hi)))

theorem score_bound {p : ℕ} {s : ℝ} (hs : 2 < s) {T : Finset ℕ} {X : Pattern}
    (hx : admissible p T X) : interaction s T X X ≤ kappa p s := by
  have ha : allowed p T (fun i => ‖X i‖) :=
    fun i hi hp => norm_eq_zero.mpr (hx.1 i hi hp)
  apply (envelope hs (y := fun i => ‖X i‖) fun i _ => angular_norm _ _).trans
  exact (optimal p hs _ _ ha).trans (mul_le_of_le_one_right (kappa_pos p hs).le hx.2.2)

theorem cross_bound {p : ℕ} {s : ℝ} (hs : 2 < s) {T : Finset ℕ} {X Y : Pattern}
    (hx : admissible p T X) (hy : admissible p T Y) :
    |interaction s T X Y| ≤ kappa p s :=
  (interaction_mean hs T X Y).trans (by linarith only [score_bound hs hx, score_bound hs hy])

end Mediation.Harmonic
