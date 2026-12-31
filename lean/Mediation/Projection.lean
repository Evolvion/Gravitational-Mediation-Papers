import Mediation.Record
import Mediation.Geometry

/-! The operator-norm inequality for the four measured coordinates.
Theorems use scalar test vectors rather than a matrix norm implementation. -/
noncomputable section
namespace Mediation.Record
open ComplexConjugate
set_option maxHeartbeats 1300000

theorem mass_nonneg (z : Four) : 0 ≤ mass z :=
  add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

theorem areaA (z : Four) :
    (mA z).im*(nA z).re-(mA z).re*(nA z).im = 8*twist z := by
  simp [mA,nA,twist,rectangle,Complex.mul_re,Complex.mul_im]
  ring

theorem areaB (z : Four) :
    (mB z).im*(nB z).re-(mB z).re*(nB z).im = 8*twist z := by
  simp [mB,nB,twist,rectangle,Complex.mul_re,Complex.mul_im]
  ring

theorem row_bound (m n : ℂ) (u v : ℝ) (hz : m.im*n.re-m.re*n.im=0) :
    (u*|m.re|+v*|n.im|)^2 ≤ (u*m.re-v*n.im)^2+(u*m.im+v*n.re)^2 := by
  have he : |m.im| * |n.re|=|m.re| * |n.im| := by
    rw [← abs_mul,← abs_mul, sub_eq_zero.mp hz]
  linarith only [sq_nonneg (u*|m.im|-v*|n.re|),
    congrArg (fun r : ℝ => 2*u*v*r) he,congrArg (fun r : ℝ => 2*u*v*r) hz,
    congrArg (fun r : ℝ => u^2*r) (sq_abs m.re),
    congrArg (fun r : ℝ => u^2*r) (sq_abs m.im),
    congrArg (fun r : ℝ => v^2*r) (sq_abs n.re),
    congrArg (fun r : ℝ => v^2*r) (sq_abs n.im)]

theorem contraction (z : Four) (hz : RealPhase z) (u v : ℝ) :
    (u*|(mA z).re|+v*|(nA z).im|)^2 + (u*|(nB z).im|+v*|(mB z).re|)^2 ≤
      (u^2+v^2)*mass z^2 := by
  have p := row_bound (mA z) (nA z) u v (by rw [areaA,hz,mul_zero])
  have q := row_bound (mB z) (nB z) v u (by rw [areaB,hz,mul_zero])
  have h := four_identity z u v
  rw [hz,mul_zero,add_zero] at h
  unfold hA hB iA iB at h
  unfold mass
  linarith only [p,q,h,mul_nonneg (add_nonneg (sq_nonneg u) (sq_nonneg v))
    (sq_nonneg (evenMass z-oddMass z))]

def pairing (a b c d t s u v : ℝ) :=
  t*(u*|a|+v*|b|)+s*(u*|c|+v*|d|)

theorem dual_unit (z : Four) (hz : RealPhase z) (t s u v : ℝ)
    (ht : t^2+s^2=1) (hu : u^2+v^2=1) :
    pairing (mA z).re (nA z).im (nB z).im (mB z).re t s u v ≤ mass z := by
  let a := u*|(mA z).re|+v*|(nA z).im|
  let b := u*|(nB z).im|+v*|(mB z).re|
  have h : a^2+b^2 ≤ mass z^2 := by simpa [a,b,hu] using contraction z hz u v
  change t*a+s*b ≤ mass z
  apply le_of_sq_le_sq _ (mass_nonneg z)
  linarith only [h,congrArg (fun r : ℝ => r*(a^2+b^2)) ht, sq_nonneg (s*a-t*b)]

theorem mixture_contraction {ι : Type*} (F : Finset ι) (x : ι → Four)
    (h : ∀ i ∈ F, RealPhase (x i)) (t s u v : ℝ)
    (ht : t^2+s^2=1) (hu : u^2+v^2=1) (pt : 0 ≤ t) (ps : 0 ≤ s)
    (pu : 0 ≤ u) (pv : 0 ≤ v) :
    pairing (∑ i ∈ F, (mA (x i)).re) (∑ i ∈ F, (nA (x i)).im)
      (∑ i ∈ F, (nB (x i)).im) (∑ i ∈ F, (mB (x i)).re) t s u v ≤
      ∑ i ∈ F, mass (x i) := by
  have hh := Finset.sum_le_sum (s := F) (fun i hi => dual_unit (x i) (h i hi) t s u v ht hu)
  simp only [pairing,Finset.sum_add_distrib,← Finset.mul_sum] at hh
  apply le_trans _ hh
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ pt
    exact add_le_add (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ F) pu)
      (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ F) pv)
  · apply mul_le_mul_of_nonneg_left _ ps
    exact add_le_add (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ F) pu)
      (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ F) pv)

theorem twist_abs (z : Four) :
    16*|twist z| ≤ mass z ^ 2 := by
  have he : |twist z| ≤ ‖z.a‖*‖z.d‖*(‖z.b‖*‖z.c‖) := by
    unfold twist rectangle
    exact (Complex.abs_im_le_norm _).trans_eq (by simp)
  have p := sq_nonneg (‖z.a‖-‖z.d‖)
  have q := sq_nonneg (‖z.b‖-‖z.c‖)
  rw [mass,evenMass,oddMass]
  simp only [Complex.normSq_eq_norm_sq]
  have h1 : 2*‖z.a‖*‖z.d‖ ≤ ‖z.a‖^2+‖z.d‖^2 := by linarith
  have h2 : 2*‖z.b‖*‖z.c‖ ≤ ‖z.b‖^2+‖z.c‖^2 := by linarith
  linarith only [he,mul_le_mul h1 h2 (by positivity) (by positivity),
    sq_nonneg (‖z.a‖^2+‖z.d‖^2-(‖z.b‖^2+‖z.c‖^2))]

theorem quantum (z : Four) : |read z| ≤ Real.sqrt 2 * mass z := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (mass_nonneg z))
  rw [sq_abs,mul_pow,Real.sq_sqrt (by norm_num)]
  linarith only [phase_bound z,twist_abs z,le_abs_self (twist z)]

end Mediation.Record
