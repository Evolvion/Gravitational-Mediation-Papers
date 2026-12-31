import Mediation.WitnessWeights

/-! Derive the slope in the three-choice test directly from the ordered
second moments of (a, a†, b, b†). These moments need not be real or
phase aligned. In particular no condition is imposed on local squeezing. -/

noncomputable section
namespace Mediation.Probe
open scoped ComplexConjugate
open Finset
set_option maxHeartbeats 4500000

abbrev Moments := Fin 4 → Fin 4 → ℂ
def mode : Fin 4 → Label := ![a, -a, b, -b]

/-- Coefficient of Mᵢⱼ in ⟨HₜHₛ − (Hₛ²+Hₜ²)/2⟩. -/
def term (i j : Label) (e : Entry) :=
  atom j i e - (atom (i+j) 0 e + atom 0 (i+j) e)/2

def exponent (M : Moments) (e : Entry) :=
  ∑ i, ∑ j, M i j * term (mode i) (mode j) e

theorem diagonal_zero (M : Moments) (s : Label) : exponent M (s,s) = 0 := by
  have ht (i j : Label) : term i j (s,s) = 0 := by
    simp only [term,atom,wave_zero,← wave_mul]
    ring
  simp [exponent,ht]

theorem term_sum (u : ℂ) (i j : Label) :
    ∑ e, weight u e * term i j e =
      9/2 * (coeff u j i - (coeff u (i+j) 0 + coeff u 0 (i+j))/2) := by
  simp only [term,mul_sub,mul_div_assoc',mul_add,sum_sub_distrib,
    ← sum_div,sum_add_distrib,coefficient]

theorem contraction (M : Moments) (u : ℂ) :
    ∑ e, weight u e * exponent M e =
      -9/4 * (u*(M 0 2 + M 2 0) + conj u*(M 1 3 + M 3 1) + 2*M 1 0 + 2*M 3 2) := by
  simp only [exponent,mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset Entry)) (t := (univ : Finset (Fin 4)))]
  simp only [mul_left_comm (weight u _) (M _ _),← mul_sum,term_sum]
  simp only [Fin.sum_univ_four,mode,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three]
  simp (config := {decide := true}) [coeff,delta]
  ring

/-- Only the cross moments and number expectations enter the test. -/
def gap (M : Moments) : ℝ := ‖M 0 2‖ - ((M 1 0).re + (M 3 2).re)/2

structure Aligned (M : Moments) (u : ℂ) : Prop where
  unit : ‖u‖ = 1
  ab : M 2 0 = M 0 2
  starAB : M 1 3 = conj (M 0 2)
  starBA : M 3 1 = conj (M 0 2)
  phase : (u * M 0 2).re = -‖M 0 2‖

theorem slope_eq {M : Moments} {u : ℂ} (h : Aligned M u) :
    Detector.slope off (weight u) (exponent M) = gap M := by
  have hz := decompose (fun e => weight u e * exponent M e)
  simp only [diagonal_zero,mul_zero,sum_const_zero,add_zero,contraction] at hz
  rw [Detector.slope,← sum_div,← Complex.re_sum,hz,h.ab,h.starAB,h.starBA,gap]
  have hp := h.phase
  simp only [Complex.mul_re,Complex.add_re,Complex.add_im,Complex.conj_re,
    Complex.conj_im] at hp ⊢
  norm_num
  linarith only [hp]

end Mediation.Probe
