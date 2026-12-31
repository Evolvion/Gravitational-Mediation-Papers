import Mediation.Series

/-! Four rational endpoint tests. The sign decisions use the Lean kernel,
including the integer divisions in the 144-term sums. -/
noncomputable section
namespace Mediation.Distance
open Mediation.Series Mediation.Secular
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

def root (s : ℝ) := (s-Real.sqrt (s^2-4))/2
def level := Real.sqrt (1/2)
def diagonal (u : ℝ) (i : ℕ) := level-u*u^(2*(i+1))
def vector (u : ℝ) (i : ℕ) := u^(i+1)
def moment (u : ℝ) (i : ℕ) := ((i:ℝ)+1)*u^(i+1)

def safe (u : ℝ) (extra : Bool) :=
  boundedForm (diagonal u) (vector u) (if extra then moment u else fun _ => 0)
    (u-level)

theorem bracket {s a b : ℝ}
    (h1 : 0 ≤ s-2*a)
    (h2 : s^2-4 ≤ (s-2*a)^2) (h3 : (s-2*b)^2 ≤ s^2-4) :
    a ≤ root s ∧ root s ≤ b := by
  have ha := (Real.sqrt_le_iff).mpr ⟨h1,h2⟩
  have hb := Real.le_sqrt_of_sq_le h3
  unfold root
  constructor <;> linarith

def llo : ℕ := 707106781186547524
def lhi : ℕ := 707106781186547525

theorem level_bounds : 0.70 ≤ de llo ∧ de llo ≤ level ∧ level ≤ de lhi := by
  unfold level
  rw [Real.le_sqrt (de_nonneg _) (by norm_num),Real.sqrt_le_iff]
  norm_num [de,llo,lhi,Q]

def rangeOK (u : ℝ) (a b : ℕ) :=
  0.8 ≤ de a ∧ de a ≤ u ∧ u ≤ de b ∧ de b ≤ 0.86

def bot (a j : ℕ) := de (subtotal a lhi j 144)
def top (b j : ℕ) := de (subtotal b llo j 144+144)+1/10^12

theorem sums {u : ℝ} {a b j : ℕ} (h : rangeOK u a b) (hj : j ≤ 2) :
    HasSum (term u level j) (total u level j) ∧
    bot a j ≤ total u level j ∧ total u level j ≤ top b j := by
  obtain ⟨_,h1,h2,h3⟩ := h
  obtain ⟨h4,h5,h6⟩ := level_bounds
  exact enclose hj h1 h2 h3 h4 h5 h6

theorem domain {u : ℝ} {a b : ℕ} (h : rangeOK u a b) :
    0 < de a - de lhi ∧ 0 < u-level ∧ (∀ i, 0 < diagonal u i) := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  obtain ⟨h4,h5,h6⟩ := level_bounds
  have hh : de lhi < 0.8 := by norm_num [de,lhi,Q]
  exact ⟨by linarith, by linarith,
    positive_den ((de_nonneg a).trans h1) (h2.trans h3) (h4.trans h5)⟩

theorem fixed_mass_test {u : ℝ} {a b : ℕ} (h : rangeOK u a b) :
    safe u false ↔ (u-level)*total u level 0 ≤ 1 := by
  obtain ⟨_,hg,hw⟩ := domain h
  apply fixed_mass hw hg.le
  apply (sums h (show 0 ≤ 2 by decide)).1.congr_fun
  intro i
  simp only [diagonal,vector,term,pow_zero,one_mul,← pow_mul]
  rw [Nat.mul_comm (i+1) 2]

theorem fixed_moment_test {u : ℝ} {a b : ℕ} (h : rangeOK u a b)
    (ht : 0 < bot a 2) :
    safe u true ↔ (u-level)*(total u level 0-total u level 1^2/total u level 2) ≤ 1 := by
  obtain ⟨_,hg,hw⟩ := domain h
  obtain ⟨h₂,hh,_⟩ := sums h (show 2 ≤ 2 by decide)
  simp only [safe, ite_true]
  refine fixed_moment hw hg.le ?_ ?_ ?_ (ht.trans_le hh)
  · apply (sums h (show 0 ≤ 2 by decide)).1.congr_fun
    intro i
    simp only [diagonal,vector,term,pow_zero,one_mul,← pow_mul]
    rw [Nat.mul_comm (i+1) 2]
  · apply (sums h (show 1 ≤ 2 by decide)).1.congr_fun
    intro i
    simp only [diagonal,moment,vector,term,pow_one,mul_assoc,← pow_add]
    rw [two_mul]
  · apply h₂.congr_fun
    intro i
    simp only [diagonal,moment,term,mul_pow,← pow_mul]
    rw [Nat.mul_comm (i+1) 2]

theorem first_unsafe {u : ℝ} {a b : ℕ} (h : rangeOK u a b)
    (hi : 1 < (de a-de lhi)*bot a 0) : ¬ safe u false := by
  rw [fixed_mass_test h, not_le]
  exact hi.trans_le (mul_le_mul (sub_le_sub h.2.1 level_bounds.2.2)
    (sums h (show 0 ≤ 2 by decide)).2.1 (de_nonneg _) (domain h).2.1.le)

theorem first_safe {u : ℝ} {a b : ℕ} (h : rangeOK u a b)
    (hi : (de b-de llo)*top b 0 < 1) : safe u false := by
  rw [fixed_mass_test h]
  have hb := (sums h (show 0 ≤ 2 by decide)).2
  have pos := (domain h).2.1.le.trans (sub_le_sub h.2.2.1 level_bounds.2.1)
  exact (mul_le_mul (sub_le_sub h.2.2.1 level_bounds.2.1) hb.2
    ((de_nonneg _).trans hb.1) pos).trans hi.le

theorem second_unsafe {u : ℝ} {a b : ℕ} (h : rangeOK u a b)
    (ht : 0 < bot a 2) (hp : 0 ≤ bot a 0-top b 1^2 / bot a 2)
    (hi : 1 < (de a-de lhi)*(bot a 0-top b 1^2 / bot a 2)) : ¬ safe u true := by
  rw [fixed_moment_test h ht, not_le]
  have h0 := (sums h (show 0 ≤ 2 by decide)).2
  have h1 := (sums h (show 1 ≤ 2 by decide)).2
  have h2 := (sums h (show 2 ≤ 2 by decide)).2
  have hs := pow_le_pow_left₀ ((de_nonneg _).trans h1.1) h1.2 2
  exact hi.trans_le (mul_le_mul (sub_le_sub h.2.1 level_bounds.2.2)
    (sub_le_sub h0.1 (div_le_div₀ (sq_nonneg _) hs ht h2.1)) hp (domain h).2.1.le)

theorem second_safe {u : ℝ} {a b : ℕ} (h : rangeOK u a b)
    (ht : 0 < bot a 2) (hp : 0 ≤ top b 0-bot a 1^2/top b 2)
    (hi : (de b-de llo)*(top b 0-bot a 1^2 / top b 2) < 1) : safe u true := by
  rw [fixed_moment_test h ht]
  have h0 := (sums h (show 0 ≤ 2 by decide)).2
  have h1 := (sums h (show 1 ≤ 2 by decide)).2
  have h2 := (sums h (show 2 ≤ 2 by decide)).2
  have hs := pow_le_pow_left₀ (de_nonneg _) h1.1 2
  have hi' := sub_le_sub h0.2 (div_le_div₀ (sq_nonneg _) hs (ht.trans_le h2.1) h2.2)
  exact (mul_le_mul_of_nonneg_left hi' (domain h).2.1.le).trans
    ((mul_le_mul_of_nonneg_right (sub_le_sub h.2.2.1 level_bounds.2.1) hp).trans hi.le)

end Mediation.Distance
