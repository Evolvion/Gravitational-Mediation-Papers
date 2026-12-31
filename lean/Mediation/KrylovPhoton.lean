import Mediation.KrylovWords

/-! Number-state amplitudes in the discarded mode. The falling factorial
makes the terms beyond the available occupation vanish. The two factorial
normalizers are applied after taking the squared norm. -/

noncomputable section
namespace Mediation.Krylov
open Matrix Finset Mediation.Fock
open scoped Matrix
set_option maxHeartbeats 2600000

variable {n : ℕ} {δ : ℝ} {T : Op n} {A : Channel}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Idx n → E}

def amplitude (W : ℕ → ℕ → E) (k h : ℕ) : E :=
  ∑ j ∈ range (k+1), ((-1:ℂ)^(k-j) * (h.descFactorial j:ℂ) * (k.choose j:ℂ)) •
    W (k-j) (h-j)

def probTerm (W : ℕ → ℕ → E) (k h : ℕ) : ℝ :=
  ‖amplitude W k h‖^2 / (k.factorial * (h.factorial:ℝ))

def Hits (A : Channel) (W : ℕ → ℕ → E) : Prop :=
  ∀ k, HasSum (probTerm W k) (response A k)

def majorant (k h : ℕ) : ℝ := ((2:ℝ)^(k*2))^h / h.factorial

def total (k : ℕ) : ℝ := ∑' h, majorant k h

theorem majorant_nonneg (k h : ℕ) : 0 ≤ majorant k h := by unfold majorant; positivity

theorem majorant_summable (k : ℕ) : Summable (majorant k) :=
  Real.summable_pow_div_factorial _

theorem total_nonneg (k : ℕ) : 0 ≤ total k := tsum_nonneg (majorant_nonneg k)

theorem term_nonneg (W : ℕ → ℕ → E) (k h : ℕ) : 0 ≤ probTerm W k h := by
  unfold probTerm
  positivity

theorem term_bound {W : ℕ → ℕ → E} {k h : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (hu : ‖amplitude W k h‖ ≤ (h+1:ℝ)^k * b) :
    probTerm W k h ≤ majorant k h * b^2 := by
  have he : (h+1:ℝ) ≤ 2^h := by exact_mod_cast (Nat.lt_two_pow_self (n:=h))
  have hk : 1 ≤ (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hh := pow_le_pow_left₀ (norm_nonneg _) (hu.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) he k) hb)) 2
  rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm h,pow_mul] at hh
  unfold probTerm majorant
  apply (div_le_div₀ (by positivity) hh (show (0:ℝ)<h.factorial by positivity)
    (le_mul_of_one_le_left (by positivity) hk)).trans_eq
  ring

theorem vacuum_component (W : ℕ → ℕ → E) (h : ℕ) :
    probTerm W 0 h = ‖W 0 h‖^2 / h.factorial := by
  simp [probTerm,amplitude]

theorem vacuum_moments (h : Hits A (word D T)) : Moments T D (vacuum A) := by
  intro i
  have he := (h 0).summable.le_tsum i.val (fun j _ => term_nonneg _ _ j)
  rw [(h 0).tsum_eq,vacuum_component] at he
  rw [word,chainOp,pow_zero,Matrix.one_mul] at he
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (show 0 ≤ vacuum A from response_nonneg A 0),mul_comm]
  exact (div_le_iff₀ (by positivity)).mp he

theorem unit_word (h : Hits A (word D T)) (i : ℕ) (hi : i ≤ 1) :
    ‖word D T 0 i‖ ≤ Real.sqrt (vacuum A) := by
  have he := (h 0).summable.le_tsum i (fun j _ => term_nonneg _ _ j)
  have hc : i.factorial = 1 := by interval_cases i <;> decide
  rw [(h 0).tsum_eq,vacuum_component,hc,Nat.cast_one,div_one] at he
  exact Real.le_sqrt_of_sq_le he

theorem amplitude_bound {W : ℕ → ℕ → E} {b : ℝ}
    (hw : ∀ p h, ‖W p h‖ ≤ b) (k h : ℕ) :
    ‖amplitude W k h‖ ≤ (h+1:ℝ)^k * b := by
  rw [amplitude,add_pow,sum_mul]
  apply norm_sum_le_of_le
  intro j _
  simp only [norm_smul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    Complex.norm_natCast,mul_one]
  have he : (h.descFactorial j:ℝ) ≤ (h:ℝ)^j := by exact_mod_cast Nat.descFactorial_le_pow h j
  exact mul_le_mul (mul_le_mul_of_nonneg_right he (by positivity)) (hw _ _)
    (norm_nonneg _) (by positivity)

theorem response_bound {W : ℕ → ℕ → E} (h : Hits A W) {b : ℝ} (hb : 0 ≤ b)
    (hw : ∀ p h, ‖W p h‖ ≤ b) (k : ℕ) :
    response A k ≤ total k * b^2 := by
  rw [← (h k).tsum_eq,total,← tsum_mul_right]
  exact (h k).summable.tsum_le_tsum (fun j => term_bound hb (amplitude_bound hw k j))
    ((majorant_summable k).mul_right _)

theorem one_amplitude (W : ℕ → ℕ → E) (h : ℕ) :
    amplitude W 1 h = (h:ℂ) • W 0 (h-1) - W 1 h := by
  simp [amplitude,sum_range_succ,sub_eq_neg_add]

theorem one_initial (W : ℕ → ℕ → E) :
    probTerm W 1 0 = ‖W 1 0‖^2 := by simp [probTerm,one_amplitude]

end Mediation.Krylov
