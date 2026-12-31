import Mediation.PolygonTest

/-! The displacement protocol for any two polygon sizes. Its only model
input is the same ordered-moment Gaussian kernel as for three choices.
Both local resets are included in the unit-trace two-qubit output. -/

noncomputable section
namespace Mediation.RingProbe
open scoped Matrix ComplexOrder ComplexConjugate
open Finset Matrix Mediation.Field Mediation.Kernel
set_option maxHeartbeats 2300000
variable {k l : ℕ}

def drives (k l : ℕ) : Matrix (Fin 4) (Label k l) ℂ := Matrix.of fun i s => wave (mode k l i) s

def gram (k l : ℕ) (M : Probe.Moments) := (drives k l)ᴴ * Probe.covariance M * drives k l

theorem gram_positive (k l : ℕ) {M : Probe.Moments} (h : (Probe.covariance M).PosSemidef) :
    (gram k l M).PosSemidef := h.conjTranspose_mul_mul_same _

theorem gram_entry (M : Probe.Moments) (t s : Label k l) :
    gram k l M t s = ∑ i, ∑ j, M i j * wave (mode k l i) t * wave (mode k l j) s := by
  rw [gram, Matrix.mul_assoc]
  simp only [Matrix.mul_apply,drives,Probe.covariance,conjTranspose_apply,Matrix.of_apply,
    Complex.star_def,wave_conj,mul_sum]
  have h (i : Fin 4) : -mode k l i = mode k l (Probe.adj i) := by
    fin_cases i <;> simp [mode,Probe.adj]
  have swap (f : Fin 4 → ℂ) : ∑ i, f (Probe.adj i) = ∑ i, f i := by
    simp [Fin.sum_univ_four,Probe.adj]
    abel
  rw [← swap (fun i => ∑ j, M i j * wave (mode k l i) t * wave (mode k l j) s)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [h]
  ring

theorem exponent_eq (M : Probe.Moments) (s t : Label k l) :
    exponent k l M (s,t) = gram k l M t s - (gram k l M s s + gram k l M t t)/2 := by
  simp only [gram_entry,exponent,Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,
    smul_eq_mul,term,atom,← wave_mul,wave_zero,← sum_add_distrib,sum_div,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def kernel (k l : ℕ) (M : Probe.Moments) (x : ℝ) : Entry k l → ℂ :=
  fun e => Complex.exp (↑x * exponent k l M e)

def output (k l : ℕ) (M : Probe.Moments) (x : ℝ) :=
  decode (rotate (branchState (kernel k l M x)))

theorem branch_positive (k l : ℕ) {M : Probe.Moments} (h : (Probe.covariance M).PosSemidef)
    {x : ℝ} (hx : 0 ≤ x) : (branchState (kernel k l M x)).PosSemidef := by
  have hp := gaussian_positive (gram_positive k l h).transpose hx
  convert hp.smul (inv_nonneg.mpr (size_pos k l).le) using 1
  ext i j
  simp [branchState,kernel,gaussian,centered,exponent_eq,Complex.real_smul]
  ring

theorem branch_trace (k l : ℕ) (M : Probe.Moments) (x : ℝ) :
    (branchState (kernel k l M x)).trace = 1 := by
  have hd (s : Label k l) : exponent k l M (s,s) = 0 := by
    rw [exponent_eq]
    ring
  simp only [trace,diag_apply,branchState,kernel,of_apply,hd,mul_zero,Complex.exp_zero,
    sum_const,card_univ,nsmul_eq_mul,size_card]
  rw [← mul_div_assoc, mul_one, div_self (size_ne k l)]

theorem output_state (k l : ℕ) {M : Probe.Moments} (h : (Probe.covariance M).PosSemidef)
    {x : ℝ} (hx : 0 ≤ x) :
    (output k l M x).PosSemidef ∧ (output k l M x).trace = 1 :=
  ⟨decode_positive (rotate_positive (branch_positive k l h hx)),
    by rw [output,decode_trace,rotate_trace,branch_trace]⟩

theorem excess_eq (k l : ℕ) (M : Probe.Moments) (x : ℝ) :
    excess (output k l M x) (-1) = (test k l (kernel k l M x)).re :=
  test_output _

end Mediation.RingProbe
