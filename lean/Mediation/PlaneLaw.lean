import Mediation.PlaneWave

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Each normalized qubit law is the Gaussian integral of an
explicit conditional operator. The sign of the physical path gap
is unrestricted and the common path displacement is retained. -/

variable {β : Type} [Fintype β]
open Mediation.Cell (density)

def bit (i : Bool) : ℝ := if i then 1 else 0
def gap (X : Bool → ℝ) := X true - X false

theorem loc_eq (X : Bool → ℝ) (i : Bool) : X i = X false + bit i * gap X := by
  cases i <;> simp [bit,gap]

theorem phase_split (X : Bool → ℝ) (i k : Bool) (t y z : ℝ) :
    rot ((bit i-bit k)*(gap X)^2) t * rot (gap X*(t+bit i)+X false) y *
      conj (rot (gap X*(t+bit k)+X false) z) =
    rot 1 (X i*y-X k*z) * rot (gap X*(X i-X k+(y-z))) t := by
  rw [loc_eq X i,loc_eq X k]
  unfold rot
  rw [← Complex.exp_conj,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  congr 1
  ring

theorem phase_loss (X : Bool → ℝ) (i k : Bool) (D : ℝ) :
    damping D (X i-X k) = ((if i=k then 1 else exp (-decayD X D) : ℝ) : ℂ) := by
  cases i <;> cases k <;> simp [decayD,damping,Complex.ofReal_exp]
  all_goals (congr 1; ring)

def Orbit.coeff (o : Orbit β) (p : Bool → ℝ) (u : ℝ) (i k : Bool) (t : ℝ) :=
  ((p i*p k*(if i=k then 1 else u):ℝ):ℂ) * rot ((bit i-bit k)*o.ω) t

def Orbit.joint (o : Orbit β) (p : Bool → ℝ) (u t : ℝ) : Pair Bool β :=
  Matrix.of fun s r => o.coeff p u s.1 r.1 t *
    o.v (t+bit s.1) s.2 * conj (o.v (t+bit r.1) r.2)

variable (X : Bool → ℝ) (Y : β → ℝ) (p : Bool → ℝ) {y : β → ℂ} (hy : ip y y = 1)
  (C D : ℝ)

def freq (X : Bool → ℝ) (Y : β → ℝ) (s r : Bool × β) :=
  gap X*(X s.1-X r.1+(Y s.2-Y r.2))

def coeff0 (X : Bool → ℝ) (Y : β → ℝ) (p : Bool → ℝ) (y : β → ℂ)
    (D : ℝ) (s r : Bool × β) :=
  (ray (amps p) ⊗ₖ ray y) s r * damping D (X s.1-X r.1) *
    rot 1 (X s.1*Y s.2-X r.1*Y r.2)

theorem joint_entry (s r : Bool × β) (t : ℝ) :
    (physical (gap X) (X false) Y y hy).joint p (exp (-decayD X D)) t s r =
      coeff0 X Y p y D s r * rot (freq X Y s r) t := by
  rcases s with ⟨i,j⟩
  rcases r with ⟨k,l⟩
  simp only [physical,Orbit.joint,Orbit.coeff,packet,Matrix.of_apply,map_mul,coeff0,
    kronecker_apply,ray,amps,vecMulVec_apply,Pi.star_apply,Complex.star_def,Complex.conj_ofReal,
    phase_loss,freq,Complex.ofReal_mul]
  have he := phase_split X i k t (Y j) (Y l)
  linear_combination ((p i:ℂ)*p k*((if i=k then 1 else exp (-decayD X D):ℝ):ℂ) *
    y j * conj (y l)) * he

theorem damping_original {h C : ℝ} (hh : 0 < h) (hk : (gap X)^2 = 2*C*h)
    (s : ℝ) : damping (1/(2*h)) (gap X*s) = damping C s := by
  have he : (gap X:ℂ)^2 = 2*C*h := by exact_mod_cast hk
  unfold damping
  push_cast
  rw [mul_pow,he]
  have hn := Complex.ofReal_ne_zero.mpr hh.ne'
  congr 1
  field_simp

theorem joint_average {h C : ℝ} (hh : 0 < h) (hk : (gap X)^2 = 2*C*h)
    (M : Pair Bool β) :
    (∫ t, density h t * expectation
      ((physical (gap X) (X false) Y y hy).joint p (exp (-decayD X D)) t) M) =
        expectation (law X Y C D (ray (amps p) ⊗ₖ ray y)) M := by
  let σ := fun t => density h t •
    (physical (gap X) (X false) Y y hy).joint p (exp (-decayD X D)) t
  have hi (s r : Bool × β) : Integrable (fun t => σ t s r) volume := by
    simp only [σ,Matrix.smul_apply,Complex.real_smul,joint_entry]
    exact f_char_int hh _ _
  have he (s r : Bool × β) :
      (∫ t, σ t s r) = law X Y C D (ray (amps p) ⊗ₖ ray y) s r := by
    simp only [σ,Matrix.smul_apply,Complex.real_smul,joint_entry]
    rw [f_char,freq,damping_original X hh hk,coeff0,law,Matrix.of_apply]
    · ring
    exact hh
  have hh' := (average_exp M hi he).2
  simpa only [σ,expectation,Matrix.smul_mul,trace_smul,Complex.real_smul,
    Complex.re_ofReal_mul] using hh'

end Mediation.Planes
