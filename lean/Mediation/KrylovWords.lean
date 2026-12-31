import Mediation.KrylovLeading

/-! Positive-length words in the displacement coordinate and its adjoint.
All words of length at least two carry an additional vanishing factor. -/

noncomputable section
namespace Mediation.Krylov
open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 2300000

variable {n : ℕ} {δ : ℝ} {T : Op n}

def loss (n : ℕ) (δ : ℝ) := (n+1:ℝ)*δ

theorem loss_nonneg (n : ℕ) (hd : 0 ≤ δ) : 0 ≤ loss n δ := by
  unfold loss
  positivity

theorem loss_le (hd : 0 ≤ δ) (hδ : smallRadius n δ) : loss n δ ≤ 1 := by
  have hh : δ ≤ gain n δ :=
    le_mul_of_one_le_left hd (one_le_pow₀ (by simp))
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (n+1:ℝ))).trans
    (hδ.2.trans (by norm_num))

def Step (T : Op n) (δ : ℝ) (Y : Op n) : Prop :=
  (∀ i j, ‖Y i j‖ ≤ δ) ∧
  (∀ i j, ‖Y i j‖ * weight T δ j.val ≤ δ * weight T δ i.val)

def Narrow (T : Op n) (δ : ℝ) (Y : Op n) (c : ℝ) : Prop :=
  ∀ i, ‖Y i 0‖ ≤ c * weight T δ i.val

def chainOp (T : Op n) (p h : ℕ) := Tᴴ ^ p * T ^ h

variable (H : Form T δ)
include H

theorem left_step : Step T δ T := ⟨H.small,weighted H⟩

theorem right_step : Step T δ Tᴴ :=
  ⟨fun i j => by rw [conjTranspose_apply,norm_star]; exact H.small _ _,weighted_adj H⟩

theorem step_first {Y : Op n} (S : Step T δ Y) : Narrow T δ Y 1 := by
  intro i
  rw [one_mul]
  rcases (radius H).eq_or_lt with h|h
  · exact (S.1 i 0).trans (h ▸ weight_nonneg H _)
  apply le_of_mul_le_mul_right _ h
  rw [mul_comm (weight T δ i.val) δ]
  exact S.2 i 0

omit H in
theorem step_next {Y Z : Op n} (S : Step T δ Y) (hz : Narrow T δ Z 1) :
    Narrow T δ (Y*Z) (loss n δ) := by
  intro i
  rw [Matrix.mul_apply,loss,mul_assoc]
  have he : ∑ _j : Idx n, δ * weight T δ i.val =
      (n+1:ℝ)*(δ * weight T δ i.val) := by simp [Idx]
  rw [← he]
  apply norm_sum_le_of_le
  intro j _
  rw [norm_mul]
  have h := hz j
  rw [one_mul] at h
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (S.2 i j)

theorem split_chain {p h : ℕ} (hph : 0 < p+h) :
    ∃ (Y : Op n) (a b : ℕ), Step T δ Y ∧ a+b+1 = p+h ∧
      chainOp T p h = Y * chainOp T a b := by
  cases p with
  | zero =>
    cases h with
    | zero => omega
    | succ h =>
      exact ⟨T,0,h,left_step H,by omega,by simp [chainOp,pow_succ']⟩
  | succ p =>
    exact ⟨Tᴴ,p,h,right_step H,by omega,by rw [chainOp,pow_succ',Matrix.mul_assoc,chainOp]⟩

variable (hδ : smallRadius n δ)
include hδ

theorem positive_chain (m : ℕ) (p h : ℕ) (hm : p+h = m+1) :
    Narrow T δ (chainOp T p h) 1 := by
  induction m generalizing p h with
  | zero =>
    obtain ⟨Y,a,b,S,hab,he⟩ := split_chain H (show 0 < p+h by omega)
    rw [he,show a = 0 by omega,show b = 0 by omega,
      show chainOp T 0 0 = 1 by simp [chainOp],Matrix.mul_one]
    exact step_first H S
  | succ m ih =>
    obtain ⟨Y,a,b,S,hab,he⟩ := split_chain H (show 0 < p+h by omega)
    rw [he]
    intro i
    exact (step_next S (ih a b (by omega)) i).trans
      (mul_le_mul_of_nonneg_right (loss_le (radius H) hδ) (weight_nonneg H _))

theorem long_chain (p h : ℕ) (hm : 2 ≤ p+h) :
    Narrow T δ (chainOp T p h) (loss n δ) := by
  obtain ⟨Y,a,b,S,hab,he⟩ := split_chain H (show 0 < p+h by omega)
  rw [he]
  exact step_next S (positive_chain H hδ (a+b-1) a b (by omega))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (D : Idx n → E)

omit H hδ in
theorem narrow_view {Y : Op n} {c : ℝ} (h : Narrow T δ Y c) :
    ‖view D Y‖ ≤ c * weightedMass T δ D := by
  rw [view,weightedMass,mul_sum]
  apply norm_sum_le_of_le
  intro j _
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_right (h j) (norm_nonneg _)).trans_eq (by ring)

def word (D : Idx n → E) (T : Op n) (p h : ℕ) := view D (chainOp T p h)

theorem positive_word (p h : ℕ) (hm : 0 < p+h) :
    ‖word D T p h‖ ≤ weightedMass T δ D := by
  simpa only [one_mul,word] using narrow_view D (positive_chain H hδ (p+h-1) p h (by omega))

theorem long_word (p h : ℕ) (hm : 2 ≤ p+h) :
    ‖word D T p h‖ ≤ loss n δ * weightedMass T δ D :=
  narrow_view D (long_chain H hδ p h hm)

end Mediation.Krylov
