import Mediation.ShiftBox
import Mediation.FieldFunctional
import Mediation.SeparableClosure

/-! The boundary of the finite register is negligible. The estimate
is relative entry by entry, even when the target entry vanishes. -/

noncomputable section
namespace Mediation.Field.Box
open scoped ComplexOrder Topology
open Filter
set_option maxHeartbeats 1300000
variable {α β A : Type*} [DecidableEq α] [Fintype α]

def retained (n : ℕ) (a c : α) : Finset (Grid α n) :=
  Finset.univ.filter fun i => live (step n a i) ∧ live (step n c i)

theorem count_le (n : ℕ) (a c : α) :
    (retained n a c).card ≤ (n + 2)^Fintype.card α := by
  apply (Finset.card_filter_le _ _).trans
  simp [Grid]

theorem count_ge (n : ℕ) (a c : α) :
    n^Fintype.card α ≤ (retained n a c).card := by
  let f : (α → Fin n) → Grid α n := fun i b => ⟨(i b).val + 1,by omega⟩
  have he (i : α → Fin n) (j : α) : live (step n j (f i)) := by
    intro b
    rw [step_apply]
    by_cases h : b = j
    · rw [ite_eq_left h,Ne,Fin.ext_iff,Fin.val_zero,Fin.val_add_one_of_lt']
      · omega
      · change (i b).val + 1 + 1 < n + 2
        omega
    · rw [ite_eq_right h,add_zero,Ne,Fin.ext_iff,Fin.val_zero]
      exact Nat.succ_ne_zero _
  have bound : (Finset.univ : Finset (α → Fin n)).card ≤ (retained n a c).card := by
    apply Finset.card_le_card_of_injOn f
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he i a,he i c⟩
    · intro i _ j _ hij
      funext b
      exact Fin.ext (Nat.succ.inj (congrArg Fin.val (congrFun hij b)))
  simpa [Fintype.card_fun] using bound

def fraction (n : ℕ) (a c : α) : ℝ :=
  (retained n a c).card / ((n:ℝ) + 2)^Fintype.card α

theorem fraction_limit (a c : α) : Tendsto (fun n => fraction n a c) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun n : ℕ => (n:ℝ) / ((n:ℝ)+2)) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop ht)
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards with n
    field_simp
    ring
  have low := hv.pow (Fintype.card α)
  rw [one_pow] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
  · intro n
    dsimp only [fraction]
    rw [div_pow]
    have h := Nat.cast_le (α:=ℝ) |>.mpr (count_ge n a c)
    push_cast at h
    exact div_le_div_of_nonneg_right h (by positivity)
  · intro n
    dsimp only [fraction]
    rw [div_le_iff₀ (by positivity),one_mul]
    have h := Nat.cast_le (α:=ℝ) |>.mpr (count_le n a c)
    push_cast at h
    exact h

variable [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable [Fintype β] [DecidableEq β]

def approximation (φ : Matrix β β A →ₗ[ℂ] ℂ) (V : α → A) (ω : Sq α)
    (n : ℕ) : Pair α β :=
  (((n:ℝ) + 2)^Fintype.card α)⁻¹ •
    permuted (step n) ω (moment φ (amplitude V))

theorem approximation_separable {φ : Matrix β β A →ₗ[ℂ] ℂ} (hφ : JointPositive φ)
    (V : α → A) {ω : Sq α} (hw : ω.PosSemidef) (n : ℕ) :
    Separable (approximation φ V ω n) :=
  separable_scale (permuted_separable (step n) (commute_step n) hw
    (moment_positive hφ (amplitude V))) (by positivity)

omit [Fintype β] [StarModule ℂ A] in
theorem entry (φ : Matrix β β A →ₗ[ℂ] ℂ) {V : α → A} (ω : Sq α)
    (hv : ∀ a, star (V a) * V a = 1) (hc : ∀ a c, Commute (V a) (V c))
    (n : ℕ) (p q : α × β) :
    approximation φ V ω n p q = fraction n p.1 q.1 • observed φ V ω p q := by
  let X := φ (Matrix.single q.2 p.2 (star (V q.1) * V p.1))
  have hs : (∑ i, moment φ (amplitude V) (p.2,step n p.1 i) (q.2,step n q.1 i)) =
      (retained n p.1 q.1).card • X := by
    rw [← Finset.sum_const,retained,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp only [moment,Matrix.of_apply,exact_overlap hv hc]
    split
    · rfl
    · rw [Matrix.single_zero,map_zero]
  rw [approximation,Matrix.smul_apply,permuted,Matrix.of_apply,hs,fraction,
    observed,Matrix.of_apply,div_eq_mul_inv,mul_smul,Nat.cast_smul_eq_nsmul]
  rw [smul_comm, mul_smul_comm]

omit [Fintype β] [StarModule ℂ A] in
theorem convergence (φ : Matrix β β A →ₗ[ℂ] ℂ) {V : α → A} (ω : Sq α)
    (hv : ∀ a, star (V a) * V a = 1) (hc : ∀ a c, Commute (V a) (V c)) :
    Tendsto (approximation φ V ω) atTop (𝓝 (observed φ V ω)) := by
  apply tendsto_pi_nhds.mpr
  intro p
  apply tendsto_pi_nhds.mpr
  intro q
  simp only [entry φ ω hv hc]
  simpa using (fraction_limit p.1 q.1).smul (tendsto_const_nhds (x:=observed φ V ω p q))

/-- Commuting isometries suffice, even in a general unital star algebra. -/
theorem commuting_isometries {φ : Matrix β β A →ₗ[ℂ] ℂ} (hφ : JointPositive φ)
    {V : α → A} {ω : Sq α} (hw : ω.PosSemidef)
    (hv : ∀ a, star (V a) * V a = 1) (hc : ∀ a c, Commute (V a) (V c)) :
    Separable (observed φ V ω) := by
  exact closed_separable.mem_of_tendsto (convergence φ ω hv hc)
    (Eventually.of_forall (approximation_separable hφ V hw))

end Mediation.Field.Box
