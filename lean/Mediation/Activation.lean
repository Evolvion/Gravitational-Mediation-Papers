import Mediation.RationalReplay
import Mediation.Thirteen

/-! Paper II, two-pair witness. Computational-basis Bell amplitudes are
written without the common 1/√2. After twirling, the independent copies are
a classical product distribution on these labels. Failure is scored at 2. -/

noncomputable section
namespace Mediation.Circuit
open NormedSpace
set_option maxHeartbeats 2600000

def amplitude (a b x y : Bool) : ℤ :=
  if y = (x ^^ a) then (if x && b then -1 else 1) else 0

/-- Two local controlled-NOT gates, one at each site. This equality holds
for every one of the sixteen input Bell products and every basis label. -/
theorem bilateral : ∀ a b c d x y z w : Bool,
    amplitude a b x y * amplitude c d (z ^^ x) (w ^^ y) =
      amplitude a (b ^^ d) x y * amplitude (a ^^ c) d z w := by
  decide +kernel

/-- After Bob's flips, the four Bell populations in order 00, 01, 10, 11. -/
def weights (s : V) (a b : Bool) : ℝ :=
  if a then (if b then s 2 else s 0) else (if b then s 3 else s 1)

/-- The agreement flag accepts precisely equal input parities. -/
def kept (s : V) (a phase : Bool) : ℝ :=
  ∑ b : Bool, ∑ d : Bool, if (b ^^ d) = phase then weights s a b * weights s a d else 0

def pass (s : V) : ℝ := ∑ a : Bool, ∑ b : Bool, kept s a b

def success (s : V) : ℝ :=
  2 * Real.sqrt 2 * (kept s false false - kept s false true) / pass s

def allAttempts (s : V) : ℝ := pass s * success s + (1-pass s) * 2

theorem parity (s : V) : pass s = (s 1+s 3)^2 + (s 0+s 2)^2 := by
  simp [pass,kept,weights]
  ring

theorem contrast (s : V) : kept s false false - kept s false true = (s 1-s 3)^2 := by
  simp [kept,weights]
  ring

def finalState : V := rounds (exp A) 13

theorem actual_interval {i : Fin 6} {n : ℕ} (h : encloses i n) :
    (n:ℝ)/10^15 - 1/10^29 ≤ finalState i ∧
    finalState i ≤ (n+1 : ℝ)/10^15 + 1/10^29 := by
  have he := abs_le.mp (final_error i)
  unfold finalState
  constructor <;> linarith only [he, interval h]

theorem populations :
    0.61338406554 ≤ finalState 1 + finalState 3 ∧
    finalState 1 + finalState 3 ≤ 0.61338406555 ∧
    0.38661593445 ≤ finalState 0 + finalState 2 ∧
    finalState 0 + finalState 2 ≤ 0.38661593446 ∧
    0.61140236325 ≤ finalState 1 - finalState 3 ∧
    finalState 1 - finalState 3 ≤ 0.61140236326 := by
  obtain ⟨hp,hq,hr,hw⟩ := computed_box
  have ep := actual_interval hp
  have eq := actual_interval hq
  have er := actual_interval hr
  have ew := actual_interval hw
  norm_num at ep eq er ew
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [ep,eq,er,ew]

theorem pass_bounds :
    0.5257118926 < pass finalState ∧ pass finalState < 0.5257118927 := by
  obtain ⟨a,b,c,d,_,_⟩ := populations
  rw [parity]
  constructor
  · linarith only [pow_le_pow_left₀ (by norm_num) a 2, pow_le_pow_left₀ (by norm_num) c 2]
  · linarith only [pow_le_pow_left₀ (by linarith only [a]) b 2,
      pow_le_pow_left₀ (by linarith only [c]) d 2]

theorem score_bounds :
    2.011182205 < success finalState ∧ success finalState < 2.011182207 := by
  obtain ⟨_,_,_,_,a,b⟩ := populations
  have hl : (1.41421356237 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hu : Real.sqrt 2 ≤ (1.41421356238 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  have low := mul_le_mul hl (pow_le_pow_left₀ (by norm_num) a 2)
    (sq_nonneg _) (Real.sqrt_nonneg _)
  have high := mul_le_mul hu (pow_le_pow_left₀ (by linarith only [a]) b 2)
    (sq_nonneg _) (by norm_num)
  have hp : 0 < pass finalState := by linarith only [pass_bounds]
  rw [success, contrast, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith only [low, high, pass_bounds]

/-- Every attempt counts, with the flags compared before fresh settings.
This is a closed theorem about the six-coordinate exponential and the
specified Bell-label readout, with no numerical input hypotheses. -/
theorem eight_resets :
    0.525711 < pass finalState ∧ pass finalState < 0.525712 ∧
    2.011182 < success finalState ∧ success finalState < 2.011183 ∧
    2.005878 < allAttempts finalState ∧ allAttempts finalState < 2.005879 := by
  have ps := pass_bounds
  have ss := score_bounds
  have lo : (0.011182205:ℝ) ≤ success finalState - 2 := by linarith only [ss]
  have hi : success finalState - 2 ≤ (0.011182207:ℝ) := by linarith only [ss]
  have lp := mul_le_mul ps.1.le lo (by norm_num) (by linarith only [ps])
  have up := mul_le_mul ps.2.le hi (by linarith only [lo]) (by norm_num)
  unfold allAttempts
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [ps,ss,lp,up]

end Mediation.Circuit
