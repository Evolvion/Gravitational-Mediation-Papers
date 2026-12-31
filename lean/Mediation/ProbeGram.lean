import Mediation.ProbeSlope
import Mediation.Witness

/-! The ordered four-by-four moment matrix supplies a positive branch
Gram matrix. It gives both the sign of the real part of each exponent
and the phase relations needed for the Fourier slope. -/

noncomputable section
namespace Mediation.Probe
open scoped ComplexConjugate ComplexOrder Matrix
open Finset Matrix
set_option maxHeartbeats 4200000

def adj : Fin 4 → Fin 4 := ![1,0,3,2]
def covariance (M : Moments) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => M (adj i) j

def amplitudes : Matrix (Fin 4) Label ℂ := Matrix.of fun i s => wave (mode i) s
def gram (M : Moments) := amplitudesᴴ * covariance M * amplitudes

theorem gram_positive {M : Moments} (h : (covariance M).PosSemidef) :
    (gram M).PosSemidef := h.conjTranspose_mul_mul_same _

theorem gram_entry (M : Moments) (t s : Label) :
    gram M t s = ∑ i, ∑ j, M i j * wave (mode i) t * wave (mode j) s := by
  rw [gram, Matrix.mul_assoc]
  simp only [Matrix.mul_apply,amplitudes,covariance,conjTranspose_apply,Matrix.of_apply,
    Complex.star_def,wave_conj,mul_sum]
  have h (i : Fin 4) : -mode i = mode (adj i) := by
    fin_cases i <;> simp [mode,adj]
  have swap (f : Fin 4 → ℂ) : ∑ i, f (adj i) = ∑ i, f i := by
    simp [Fin.sum_univ_four,adj]
    abel
  rw [← swap (fun i => ∑ j, M i j * wave (mode i) t * wave (mode j) s)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [h]
  ring

theorem exponent_eq (M : Moments) (s t : Label) :
    exponent M (s,t) = gram M t s - (gram M s s + gram M t t)/2 := by
  simp only [gram_entry, exponent,term,atom,← wave_mul,wave_zero,
    ← sum_add_distrib, sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem left_half {M : Moments} (h : (covariance M).PosSemidef) (e : Entry) :
    (exponent M e).re ≤ 0 := by
  obtain ⟨s,t⟩ := e
  have g := gram_positive h
  have hs := (Complex.nonneg_iff.mp
    (g.dotProduct_mulVec_nonneg (Pi.single s 1 - Pi.single t 1))).1
  have hh : (gram M t s).re = (gram M s t).re := by
    rw [← g.isHermitian.apply s t,Complex.star_def,Complex.conj_re]
  simp [mulVec_sub,star_sub,sub_dotProduct,dotProduct_sub] at hs
  rw [exponent_eq]
  simp
  linarith

theorem select_phase (c : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (u*c).re = -‖c‖ := by
  by_cases hc : c = 0
  · exact ⟨1,by simp,by simp [hc]⟩
  have hn := norm_ne_zero_iff.mpr hc
  refine ⟨-conj c / ‖c‖,?_,?_⟩
  · simp [hn]
  · have eq : -conj c / (‖c‖ : ℂ) * c = -(‖c‖:ℂ) := by
      rw [div_mul_eq_mul_div,neg_mul,mul_comm (conj c), ← cast_sq]
      push_cast
      field_simp
    rw [eq]
    simp

theorem align {M : Moments} (h : (covariance M).PosSemidef) (hab : M 2 0 = M 0 2) :
    ∃ u, Aligned M u := by
  obtain ⟨u,hn,hp⟩ := select_phase (M 0 2)
  have ha : conj (M 2 0) = M 1 3 := h.isHermitian.apply 0 3
  have hb : conj (M 0 2) = M 3 1 := h.isHermitian.apply 2 1
  rw [hab] at ha
  exact ⟨u,hn,hab,ha.symm,hb.symm,hp⟩

end Mediation.Probe
