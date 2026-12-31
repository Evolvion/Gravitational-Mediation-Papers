import Mediation.ArcSquare

/-! Reindex each real harmonic coordinate separately. A row is padded by
zeros below its order, so its coefficients start at degree m. -/

noncomputable section
namespace Mediation.ArcPoly
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

def graded (T : Finset ℕ) (X : Pattern) :=
  ∀ i ∈ T, ∀ n, i < order n → X i n = 0

def row (T : Finset ℕ) (X : Pattern) (n : ℕ) : Modes :=
  ∑ l ∈ T, X l n • e (l-order n)

def pair (T U : Finset ℕ) (X Z : Pattern) := ∑ i ∈ T ∩ U, ⟪X i,Z i⟫_ℝ

variable {T U : Finset ℕ} {X Z : Pattern} {g : Mesh}

theorem order_even (m : ℕ) : order (2*m) = m := by unfold order; omega

theorem row_at (hX : graded T X) (n l : ℕ) (hl : order n ≤ l) :
    row T X n (l-order n) = if l ∈ T then X l n else 0 := by
  rw [← coordinate,row,inner_sum]
  have hi (i : ℕ) (hi : i ∈ T) :
      ⟪e (l-order n), X i n • e (i-order n)⟫_ℝ = if l = i then X i n else 0 := by
    rw [real_inner_smul_right,coordinate]
    by_cases h : i < order n
    · simp [hX i hi n h]
    have he : l-order n = i-order n ↔ i = l := by omega
    simp [e,lp.single_apply,Pi.single_apply,he,eq_comm]
  rw [Finset.sum_congr rfl hi]
  simp

theorem row_dot (hX : graded T X) (hZ : graded U Z) (n : ℕ) :
    ⟪row T X n,row U Z n⟫_ℝ = ∑ i ∈ T ∩ U, X i n * Z i n := by
  rw [row,sum_inner,show T ∩ U = T.filter (· ∈ U) by ext; simp,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [real_inner_smul_left,coordinate]
  by_cases h : i < order n
  · simp [hX i hi n h]
  rw [row_at hZ _ _ (by omega)]
  split <;> simp

theorem row_pair (hX : graded T X) (hZ : graded U Z) :
    HasSum (fun n => ⟪row T X n,row U Z n⟫_ℝ) (pair T U X Z) := by
  simp only [row_dot hX hZ]
  exact hasSum_sum (s := T ∩ U) (f := fun i n => X i n * Z i n) fun i _ => dot _ _

theorem row_amplitude (hX : graded T X) :
    HasSum (fun n => ‖row T X n‖^2) (amplitude T X) := by
  simpa only [pair, Finset.inter_self, real_inner_self_eq_norm_sq,amplitude] using row_pair hX hX

theorem row_energy (h : Valid g) (hX : graded T X) (n : ℕ) :
    ⟪block (2*order n) (disk h) (row T X n),row T X n⟫_ℝ =
      energy (distance g) T (component X n) := by
  have hp : 0 < (disk h).val := upos h
  have hs : 0 < spacing (disk h) := lt_trans (by norm_num) (spacing_gt hp)
  rw [row,map_sum,sum_inner,energy]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_smul,real_inner_smul_left,real_inner_smul_right,real_inner_comm,coordinate,
    entries _ hp,reindexed _ hs,component,component,angular_at,angular_at]
  by_cases h1 : i < order n
  · simp [hX i hi n h1]
  by_cases h2 : j < order n
  · simp [hX j hj n h2]
  rw [Nat.sub_add_cancel (not_lt.mp h1),Nat.sub_add_cancel (not_lt.mp h2)]
  change _ * (_ * (_ * _ * pascal (distance g) i j)) = _
  ring

end Mediation.ArcPoly
