import Mediation.RawExclusion
import Mediation.TwinOverlap

/-! A pair of Alice path coordinates and their populations. Neither
population individually needs to be positive or normalized. -/

noncomputable section
namespace Mediation.Twin
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000


def scaleH (x : Bool → ℝ) (C : ℝ) := (x true-x false)^2/(2*C)
def decayD (x : Bool → ℝ) (D : ℝ) := D*(x true-x false)^2/2

structure Model where
  x : Bool → ℝ
  C : ℝ
  D : ℝ
  hc : 0 < C
  a : Bool → ℝ
  ha : ∀ i, 0 ≤ a i
  live : 0 < a false + a true
  mode : Bool
  ok : Accept mode (exp (-scaleH x C)) (exp (-decayD x D))

namespace Model

variable (s : Model)

def v : ℝ≥0 := ⟨s.C,s.hc.le⟩
def f (t : ℝ) := gaussianPDFReal 0 s.v t
def mass (q : ℝ) (i : Bool) := s.a i * s.f (q-s.x i)
def base (q : ℝ) := denom s.mode (s.mass q false) (s.mass q true)
def ratio (q : ℝ) (i : Bool) := s.mass q i/s.base q
def visibility := exp (-decayD s.x s.D)
def fusion (t : ℝ) := F (s.ratio (t+s.x false) true) (s.ratio (t+s.x true) false)

theorem var_eq : (s.v:ℝ) = s.C := rfl
theorem var_ne : s.v ≠ 0 := by rw [← NNReal.coe_ne_zero,s.var_eq]; exact s.hc.ne'
theorem f_pos (t : ℝ) : 0 < s.f t := gaussianPDFReal_pos _ _ _ s.var_ne
theorem f_int : Integrable s.f volume := integrable_gaussianPDFReal _ _
theorem f_cont : Continuous s.f := by unfold f gaussianPDFReal; fun_prop

theorem mass_pos (q : ℝ) (i : Bool) : 0 ≤ s.mass q i :=
  mul_nonneg (s.ha _) (s.f_pos _).le

theorem live_mass (q : ℝ) : 0 < s.mass q false + s.mass q true := by
  rcases lt_or_ge 0 (s.a false) with h|h
  · exact add_pos_of_pos_of_nonneg (mul_pos h (s.f_pos _)) (s.mass_pos _ _)
  · exact add_pos_of_nonneg_of_pos (s.mass_pos _ _) (mul_pos (by linarith only [s.live,h])
      (s.f_pos _))

theorem base_pos (q : ℝ) : 0 < s.base q :=
  denom_pos (s.mass_pos _ _) (s.mass_pos _ _) (s.live_mass _) _

theorem ratio_bounds (q : ℝ) (i : Bool) : 0 ≤ s.ratio q i ∧ s.ratio q i ≤ 1 := by
  have hd := denom_ge (s.mass_pos q false) (s.mass_pos q true) s.mode
  refine ⟨div_nonneg (s.mass_pos _ _) (s.base_pos _).le,(div_le_one (s.base_pos q)).mpr ?_⟩
  cases i
  · exact hd.1
  · exact hd.2

theorem zero_ratio {i : Bool} (hi : s.a i = 0) (q : ℝ) : s.ratio q (!i) = 1 := by
  rw [ratio,div_eq_one_iff_eq (s.base_pos _).ne']
  have he : s.mass q i = 0 := by rw [mass,hi,zero_mul]
  have h₀ := s.mass_pos q false
  have h₁ := s.mass_pos q true
  cases i <;> cases hm : s.mode <;>
    simp [base,denom,he,hm,max_eq_left h₀,max_eq_right h₁]

theorem mass_cont (i : Bool) : Continuous fun q => s.mass q i :=
  continuous_const.mul (s.f_cont.comp (continuous_id'.sub continuous_const))

theorem base_cont : Continuous s.base := by
  unfold base denom
  split
  · exact (s.mass_cont _).max (s.mass_cont _)
  · exact (s.mass_cont _).add (s.mass_cont _)

theorem ratio_cont (i : Bool) : Continuous fun q => s.ratio q i :=
  (s.mass_cont _).div s.base_cont (fun _ => (s.base_pos _).ne')

theorem shifted_density (t K : ℝ) :
    s.f (t-K)*s.f (t+K) = exp (-(K^2/(2*s.C)))^2 * (s.f t*s.f t) := by
  have he : exp (-(t-K)^2/(2*s.C))*exp (-(t+K)^2/(2*s.C)) =
      exp (-(K^2/(2*s.C)))^2 * (exp (-t^2/(2*s.C))*exp (-t^2/(2*s.C))) := by
    rw [sq (exp _),← exp_add,← exp_add,← exp_add,← exp_add]
    congr 1
    ring
  simp only [f,gaussianPDFReal,s.var_eq,sub_zero]
  rw [mul_mul_mul_comm,he]
  ring

theorem mass_identity (t : ℝ) :
    s.mass (t+s.x false) true * s.mass (t+s.x true) false =
      exp (-scaleH s.x s.C)^2 * (s.mass (t+s.x false) false*s.mass (t+s.x true) true) := by
  simp only [mass,add_sub_cancel_right]
  rw [show t+s.x false-s.x true = t-(s.x true-s.x false) by ring,
      show t+s.x true-s.x false = t+(s.x true-s.x false) by ring,mul_mul_mul_comm,
      s.shifted_density]
  unfold scaleH
  ring

theorem fusion_ok (t : ℝ) : s.visibility ≤ s.fusion t := by
  apply coupling (s.mass_pos _ _) (s.mass_pos _ _) (s.mass_pos _ _) (s.mass_pos _ _)
    (s.live_mass _) (s.live_mass _) (exp_pos _).le _ (s.mass_identity t) s.ok
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by have := s.hc; positivity)))

theorem fusion_pos (t : ℝ) : 0 < s.fusion t := (exp_pos _).trans_le (s.fusion_ok t)

theorem fusion_cont : Continuous s.fusion := by
  have h₁ := (s.ratio_cont true).comp (continuous_id'.add (continuous_const (y:=s.x false)))
  have h₂ := (s.ratio_cont false).comp (continuous_id'.add (continuous_const (y:=s.x true)))
  unfold fusion F
  exact ((continuous_const.sub h₁).mul h₂).sqrt.add (h₁.mul (continuous_const.sub h₂)).sqrt

end Model
end Mediation.Twin
