import Mediation.TwinAmplitude

/-! Three ancillary coordinates suffice. Only adjacent overlaps are
prescribed, and the two amplitudes orthogonal to the middle vector
can occupy distinct coordinates. -/

noncomputable section
namespace Mediation.Twin
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000

namespace Model
variable (s : Model)


def attenuation (t : ℝ) := s.visibility / s.fusion t
def phase (t : ℝ) := (s.attenuation t:ℂ)*rot (s.x false-s.x true) t
def perp (t : ℝ) := (√(1-(s.attenuation t)^2):ℂ)
def signal (i k : Bool) (t : ℝ) :=
  if i=k then (1:ℂ) else if i then conj (s.phase t) else s.phase t

def aux (i j : Bool) (p : ℝ) : Fin 3 → ℂ :=
  if i=j then
    if i then ![conj (s.phase (p+s.x true)),0,s.perp (p+s.x true)]
    else ![s.phase (p+s.x false),s.perp (p+s.x false),0]
  else ![1,0,0]

theorem atten_ok (t : ℝ) : 0 ≤ s.attenuation t ∧ s.attenuation t ≤ 1 :=
  ⟨div_nonneg (exp_pos _).le (s.fusion_pos _).le,(div_le_one (s.fusion_pos _)).mpr (s.fusion_ok _)⟩

theorem phase_norm (t : ℝ) : ‖s.phase t‖ = s.attenuation t := by
  rw [phase,norm_mul,rot_unit,mul_one,Complex.norm_of_nonneg (s.atten_ok _).1]

theorem complement (t : ℝ) :
    s.phase t * conj (s.phase t) + s.perp t * conj (s.perp t) = 1 := by
  have hh : 0 ≤ 1 - s.attenuation t ^ 2 := by
    linarith only [pow_le_pow_left₀ (s.atten_ok t).1 (s.atten_ok t).2 2]
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,s.phase_norm,perp,
    Complex.conj_ofReal,← sq,← Complex.ofReal_pow,sq_sqrt hh]
  push_cast
  ring

theorem aux_symm (i j : Bool) (p : ℝ) : s.aux i j p = s.aux j i p := by
  cases i <;> cases j <;> rfl

theorem links (i k j : Bool) (p : ℝ) :
    ∑ r : Fin 3, s.aux i j p r * conj (s.aux k j p r) = s.signal i k (p+s.x j) := by
  cases i <;> cases k <;> cases j <;> simp [Fin.sum_univ_three,aux,signal]
  · exact s.complement _
  · rw [mul_comm (conj _)]
    exact s.complement _

theorem attenuation_cont : Continuous s.attenuation :=
  continuous_const.div s.fusion_cont (fun t => (s.fusion_pos t).ne')

theorem phase_cont : Continuous s.phase := by
  have hh := s.attenuation_cont
  unfold phase rot
  fun_prop

theorem signal_cont (i k : Bool) : Continuous (s.signal i k) := by
  unfold signal
  split
  · exact continuous_const
  split
  · exact continuous_star.comp s.phase_cont
  · exact s.phase_cont

theorem signal_bound (i k : Bool) (t : ℝ) : ‖s.signal i k t‖ ≤ 1 := by
  cases i <;> cases k <;> simp [signal,s.phase_norm,(s.atten_ok t).2]

theorem damp (i k : Bool) (hik : i ≠ k) :
    damping s.D (s.x i-s.x k) = (s.visibility:ℂ) := by
  rw [damping,visibility,Complex.ofReal_exp,decayD]
  push_cast
  congr 1
  cases i <;> cases k <;> first | contradiction | ring

theorem signal_exact (i k : Bool) (t : ℝ) :
    ((if i=k then 1 else s.fusion t : ℝ):ℂ)*s.signal i k t =
      damping s.D (s.x i-s.x k) * rot (s.x i-s.x k) t := by
  by_cases he : i=k
  · subst k
    simp [signal,damping,rot]
  rw [s.damp i k he,ite_eq_right he,signal,ite_eq_right he]
  have hk : (s.fusion t:ℂ)*(s.attenuation t:ℂ) = (s.visibility:ℂ) := by
    rw [← Complex.ofReal_mul,attenuation,mul_div_cancel₀ _ (s.fusion_pos _).ne']
  have hp : conj (rot (s.x false-s.x true) t) = rot (s.x true-s.x false) t := by
    simp only [rot,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    congr 1; ring
  cases i <;> cases k <;> first | contradiction | skip
  · rw [ite_eq_right he,phase,← mul_assoc,hk]
  · rw [ite_eq_left rfl,phase,map_mul,Complex.conj_ofReal,hp,← mul_assoc,hk]

end Model
end Mediation.Twin
