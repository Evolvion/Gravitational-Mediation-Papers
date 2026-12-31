import Mediation.Orientation

/-! Equivalent homogeneous formulation of the correlation bound,
including zero arrays. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

structure eligible (A : Axes) (p : ℕ) (a : Bool) (T : Finset ℕ) (X : Pattern) : Prop where
  low : ∀ i ∈ T, i < p → X i = 0
  high : ∀ i ∈ T, ∀ n, i < order n → X i n = 0
  axes : permitted A a T X

theorem fits_eligible {A : Axes} {p : ℕ} {a : Bool} {T : Finset ℕ} {X : Pattern}
    (hx : fits A p a T X) : eligible A p a T X :=
  ⟨hx.1.1,hx.1.2.1,hx.2⟩

theorem amp_nonneg (T : Finset ℕ) (X : Pattern) : 0 ≤ amplitude T X :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem amp_zero {T : Finset ℕ} {X : Pattern} (h : amplitude T X = 0) {i : ℕ} (hi : i ∈ T) :
    X i = 0 := by
  have hh : ‖X i‖ ^ 2 ≤ amplitude T X :=
    Finset.single_le_sum (f := fun j => ‖X j‖^2) (fun _ _ => sq_nonneg _) hi
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hh.trans_eq h) (sq_nonneg _)))

theorem score_zero {T : Finset ℕ} {X : Pattern} (h : amplitude T X = 0) (s : ℝ) (Y : Pattern) :
    interaction s T X Y = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [amp_zero h hi]

theorem scale_size (T : Finset ℕ) (X : Pattern) (r : ℝ) :
    amplitude T (fun i => r • X i) = r^2 * amplitude T X := by
  simp only [amplitude,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Finset.mul_sum]

theorem normalized_fits {A : Axes} {p : ℕ} {a : Bool} {T : Finset ℕ} {X : Pattern}
    (hx : eligible A p a T X) : fits A p a T (fun i => (Real.sqrt (amplitude T X))⁻¹ • X i) := by
  refine ⟨⟨?_,?_,?_⟩,scale_permitted hx.axes (fun _ => _)⟩
  · intro i hi hp
    simp [hx.low i hi hp]
  · intro i hi n hn
    simp [lp.coeFn_smul,hx.high i hi n hn]
  · rw [scale_size,inv_pow,Real.sq_sqrt (amp_nonneg _ _)]
    exact inv_mul_le_one

theorem scale_pair (s : ℝ) (T : Finset ℕ) (X Y : Pattern) (r t : ℝ) :
    interaction s T (fun i => r • X i) (fun j => t • Y j) =
      (r*t)*interaction s T X Y := by
  simp only [interaction,Finset.mul_sum,map_smul,real_inner_smul_left,real_inner_smul_right]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem homogeneous {A : Axes} {p : ℕ} {a b : Bool} {T : Finset ℕ} {X Y : Pattern}
    {s : ℝ} (hs : 2 < s) (hx : eligible A p a T X) (hy : eligible A p b T Y) :
    |interaction s T X Y| ≤ correlation A p a b s *
      (Real.sqrt (amplitude T X) * Real.sqrt (amplitude T Y)) := by
  rcases (amp_nonneg T X).eq_or_lt with h|h
  · simp [score_zero h.symm,h.symm]
  rcases (amp_nonneg T Y).eq_or_lt with g|g
  · rw [interaction_comm,score_zero g.symm]
    simp [g.symm]
  have hi := scored hs (normalized_fits hx) (normalized_fits hy)
  rw [scale_pair,abs_mul,abs_of_pos (by positivity : 0 < (Real.sqrt (amplitude T X))⁻¹ *
    (Real.sqrt (amplitude T Y))⁻¹),← mul_inv] at hi
  exact ((inv_mul_le_iff₀ (by positivity)).mp hi).trans_eq (mul_comm _ _)

theorem identical {A : Axes} {p : ℕ} {a : Bool} {T : Finset ℕ} {X : Pattern}
    {s : ℝ} (hs : 2 < s) (hx : eligible A p a T X) :
    interaction s T X X ≤ correlation A p a a s * amplitude T X := by
  have h := (le_abs_self _).trans (homogeneous hs hx hx)
  rwa [Real.mul_self_sqrt (amp_nonneg _ _)] at h

end Mediation.Harmonic
