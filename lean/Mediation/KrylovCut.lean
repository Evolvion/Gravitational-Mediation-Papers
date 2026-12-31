import Mediation.FockUpper

/-! A normal upper Hessenberg matrix has exactly balanced flow across
every initial segment. A running minimum of the subdiagonal moduli then
controls both directions of every matrix entry, including zero cuts. -/

noncomputable section
namespace Mediation.Krylov
open Matrix Finset
open scoped Matrix ComplexConjugate
set_option maxHeartbeats 1600000

abbrev Idx (n : ℕ) := Fin (n+1)
abbrev Op (n : ℕ) := Matrix (Idx n) (Idx n) ℂ

variable {n : ℕ} {δ : ℝ} {T : Op n}

structure Form (T : Op n) (δ : ℝ) : Prop where
  normal : T*Tᴴ = Tᴴ*T
  hess : ∀ i j, j.val+1 < i.val → T i j = 0
  small : ∀ i j, ‖T i j‖ ≤ δ

def edge (T : Op n) (j : ℕ) : ℝ :=
  if h : j < n then ‖T ⟨j+1,by omega⟩ ⟨j,by omega⟩‖ else 0

def weight (T : Op n) (δ : ℝ) : ℕ → ℝ
  | 0 => δ
  | j+1 => min (weight T δ j) (edge T j)

theorem edge_nonneg (T : Op n) (j : ℕ) : 0 ≤ edge T j := by
  unfold edge
  split <;> positivity

theorem weight_mono (T : Op n) (δ : ℝ) : Antitone (weight T δ) :=
  antitone_nat_of_succ_le fun _ => min_le_left _ _

theorem weight_le (T : Op n) (δ : ℝ) (i : ℕ) : weight T δ i ≤ δ :=
  weight_mono T δ (Nat.zero_le i)

variable (H : Form T δ)

include H

theorem radius : 0 ≤ δ := (norm_nonneg _).trans (H.small 0 0)

theorem weight_nonneg (i : ℕ) : 0 ≤ weight T δ i := by
  induction i with
  | zero => exact radius H
  | succ i ih => exact le_min ih (edge_nonneg T i)

theorem edge_le (j : ℕ) : edge T j ≤ δ := by
  unfold edge
  split
  · exact H.small _ _
  · exact radius H

theorem row_eq_col (i : Idx n) : ∑ j, ‖T i j‖^2 = ∑ j, ‖T j i‖^2 := by
  have he := congrArg (fun M : Op n => M i i) H.normal
  simp only [mul_apply,conjTranspose_apply,Complex.star_def] at he
  simpa only [mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_sum,Complex.ofReal_inj] using he

theorem cut_balance (S : Finset (Idx n)) :
    ∑ i ∈ S, ∑ j ∈ Sᶜ, ‖T i j‖^2 = ∑ i ∈ S, ∑ j ∈ Sᶜ, ‖T j i‖^2 := by
  have he := sum_congr (s₁:=S) rfl fun i _ => row_eq_col H i
  simp_rw [← sum_add_sum_compl S] at he
  rw [sum_add_distrib,sum_add_distrib,Finset.sum_comm (s:=S) (t:=S)] at he
  exact add_left_cancel he

theorem cut_sq (j : ℕ) (hj : j < n) :
    let S := univ.filter (fun i : Idx n => i.val ≤ j)
    ∑ i ∈ S, ∑ b ∈ Sᶜ, ‖T i b‖^2 = edge T j ^ 2 := by
  let S := univ.filter (fun i : Idx n => i.val ≤ j)
  let a : Idx n := ⟨j,by omega⟩
  let b : Idx n := ⟨j+1,by omega⟩
  have hs (i : Idx n) : i ∈ S ↔ i.val ≤ j := by simp [S]
  have hc (i : Idx n) : i ∈ Sᶜ ↔ j < i.val := by simp [hs]
  dsimp only
  rw [cut_balance H S]
  rw [sum_eq_single a]
  · rw [sum_eq_single b]
    · simp [edge,hj,a,b]
    · intro i hi hne
      have h := (hc i).mp hi
      have h' : i.val ≠ j+1 := fun e => hne (Fin.ext e)
      rw [H.hess i a (by dsimp [a]; omega)]
      simp
    · exact fun h => (h ((hc b).mpr (Nat.lt_succ_self _))).elim
  · intro i hi hne
    apply sum_eq_zero
    intro l hl
    have h := (hs i).mp hi
    have h' : i.val ≠ j := fun e => hne (Fin.ext e)
    have h'' := (hc l).mp hl
    rw [H.hess l i (by omega)]
    simp
  · exact fun h => (h ((hs a).mpr le_rfl)).elim

theorem crossing (a b : Idx n) (j : ℕ) (ha : a.val ≤ j) (hb : j < b.val) :
    ‖T a b‖ ≤ edge T j ∧ ‖T b a‖ ≤ edge T j := by
  have h := cut_sq H j (by omega)
  let S := univ.filter (fun i : Idx n => i.val ≤ j)
  have ha' : a ∈ S := mem_filter.mpr ⟨mem_univ _,ha⟩
  have hb' : b ∈ Sᶜ := by simp [S,hb]
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (edge_nonneg _ _)).mp
    rw [← h]
    exact (single_le_sum (f:=fun i => ‖T a i‖^2) (fun _ _ => by positivity) hb').trans
      (single_le_sum (f:=fun i => ∑ j ∈ Sᶜ, ‖T i j‖^2) (fun _ _ => by positivity) ha')
  · apply (sq_le_sq₀ (norm_nonneg _) (edge_nonneg _ _)).mp
    rw [← h,cut_balance H S]
    exact (single_le_sum (f:=fun i => ‖T i a‖^2) (fun _ _ => by positivity) hb').trans
      (single_le_sum (f:=fun i => ∑ j ∈ Sᶜ, ‖T j i‖^2) (fun _ _ => by positivity) ha')

theorem walk (a b : Idx n) (z : ℝ) (hz : z ≤ δ)
    (hc : ∀ j, a.val ≤ j → j < b.val → z ≤ edge T j) :
    z * weight T δ a.val ≤ δ * weight T δ b.val := by
  have H' (k : ℕ) (hk : k ≤ b.val) :
      z * weight T δ a.val ≤ δ * weight T δ k := by
    induction k with
    | zero =>
      exact mul_le_mul hz (weight_le _ _ _) (weight_nonneg H _) (radius H)
    | succ k ih =>
      by_cases h : k < a.val
      · exact mul_le_mul hz (weight_mono _ _ h) (weight_nonneg H _) (radius H)
      rw [weight]
      rcases le_total (weight T δ k) (edge T k) with h'|h'
      · rw [min_eq_left h']
        exact ih (by omega)
      · rw [min_eq_right h',mul_comm δ]
        exact mul_le_mul (hc k (by omega) hk) (weight_le _ _ _) (weight_nonneg H _)
          (edge_nonneg _ _)
  exact H' _ le_rfl

theorem weighted (i j : Idx n) : ‖T i j‖ * weight T δ j.val ≤ δ * weight T δ i.val :=
  walk H j i _ (H.small i j) fun k hj hi => (crossing H j i k hj hi).2

theorem weighted_adj (i j : Idx n) : ‖Tᴴ i j‖ * weight T δ j.val ≤ δ * weight T δ i.val := by
  rw [conjTranspose_apply,norm_star]
  exact walk H j i _ (H.small j i) fun k hj hi => (crossing H j i k hj hi).1

end Mediation.Krylov
