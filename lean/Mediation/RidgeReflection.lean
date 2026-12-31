import Mediation.RidgeMeter

/-! Explicit Householder observables. The first three modes reflect
about the vector (p,-q,1). The fourth has eigenvalue minus one.
Changing q to −q gives the other binary setting. The two free phases
align the first two consecutive edges. -/

noncomputable section
namespace Mediation.Ridge
open scoped Matrix ComplexOrder ComplexConjugate Topology
open Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000


def house (p q : ℝ) : Four → Four → ℝ :=
  let d := den p q
  ![![1-2*p^2/d,2*p*q/d,-2*p/d,0],
    ![2*p*q/d,1-2*q^2/d,2*q/d,0],
    ![-2*p/d,2*q/d,1-2/d,0],
    ![0,0,0,-1]]

theorem house_binary (p q : ℝ) : Bell.Binary (house p q) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · have hd := (den_pos p q).ne'
    intro i j
    fin_cases i <;> fin_cases j <;> simp [house,Fin.sum_univ_four] <;> field_simp <;>
      unfold den <;> ring

theorem house_sharp (p q : ℝ) : Sharp (liftReal (house p q)) := by
  obtain ⟨he,hb⟩ := house_binary p q
  constructor
  · exact Matrix.IsHermitian.ext (fun i j => by simp [liftReal,he j i])
  · ext i j
    simp only [Matrix.mul_apply,liftReal,Matrix.of_apply,← Complex.ofReal_mul,
      ← Complex.ofReal_sum,hb,Matrix.one_apply]
    split <;> simp

def align (ω x : ℝ) : Four → ℂ := ![rot (-ω) (x-1),1,rot ω x,1]
def core (ω x p q : ℝ) (b : Bool) : Sq Four :=
  Matrix.diagonal (align ω x) * liftReal (house p (if b then -q else q)) *
    (Matrix.diagonal (align ω x))ᴴ

theorem align_unit (ω x : ℝ) (i : Four) : ‖align ω x i‖ = 1 := by
  fin_cases i <;> simp [align,rot_unit]

theorem core_sharp (ω x p q : ℝ) (b : Bool) : Sharp (core ω x p q b) := by
  apply sharp_rotate (house_sharp _ _)
  rw [diagonal_conjTranspose,diagonal_mul_diagonal]
  have hh (i : Four) : star (align ω x i) * align ω x i = 1 := by
    rw [Complex.star_def,Complex.conj_mul',align_unit]
    norm_num
  simpa only [Pi.star_apply,hh] using (diagonal_one (α:=ℂ) (n:=Four))

theorem core_entry (ω x p q : ℝ) (b : Bool) (i j : Four) :
    core ω x p q b i j =
      align ω x i * (house p (if b then -q else q) i j:ℂ) * conj (align ω x j) := by
  rw [core,diagonal_conjTranspose,mul_diagonal,diagonal_mul]
  rfl

theorem core_diag (ω x p q : ℝ) (b : Bool) (i : Four) :
    core ω x p q b i i = (house p q i i:ℂ) := by
  rw [core_entry,mul_right_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,align_unit]
  cases b <;> fin_cases i <;> simp [house,den]

theorem align_cont (ω : ℝ) (i : Four) : Continuous (fun x => align ω x i) := by
  fin_cases i <;> simp only [align,rot] <;> fun_prop

theorem core_cont (ω p q : ℝ) (b : Bool) (i j : Four) :
    Continuous (fun x => core ω x p q b i j) := by
  simp only [core_entry]
  exact ((align_cont _ _).mul continuous_const).mul (continuous_star.comp (align_cont _ _))

end Mediation.Ridge
