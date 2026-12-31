import Mediation.MovingFrame

/-! Paper II, Appendix D. The two barriers use the same
quadratic forms. Contract the normalized four-component frozen equation for
arbitrary weights, using one multiplier in all six real blocks. -/

noncomputable section
namespace Mediation.Herald
open Mediation.Spin Mediation.Geometry
set_option maxHeartbeats 3200000

/-- The two vectors are the real and imaginary parts of each local Pauli
operator. The normalized correlation and interaction can have either sign. -/
structure Frame where
  x : Axis
  u : Axis
  y : Axis
  v : Axis
  h : ℝ
  w : ℝ
  left : ortho x u
  right : ortho y v
  corr : |h| ≤ 1
  drive : |w| ≤ 1

/-- Frozen derivative of the normalized diagonal T = -diag d. -/
def diagonal (d : Axis) (f : Frame) : Axis := fun i =>
  rate (-d) f.x f.u f.y f.v f.h f.w i.succ +
    d i * rate (-d) f.x f.u f.y f.v f.h f.w 0

def blocks (ap bp am bm g M : ℝ) : Prop :=
  PSD ap bp (M-g) 0 ∧ PSD am bm (M+g) 0

def axisTest (M a b c i j k : ℝ) : Prop :=
  let p := j*b+k*c
  let q := j*c+k*b
  let m := i-a*(i*a+p)
  blocks ((p-q)/2) ((p+m)/2) ((p+q)/2) ((p-m)/2) ((m+q)/4) M

def row (p q m M h w x u y v : ℝ) :=
  p*(x^2+y^2+u^2+v^2)/2 + h*(m*u*v-q*x*y) +
  w*(m+q)*(x*v+u*y)/2 - 2*M*w*h*(x*u+y*v)

theorem signed {p q m M : ℝ}
    (ok : blocks ((p-q)/2) ((p+m)/2) ((p+q)/2) ((p-m)/2) ((m+q)/4) M)
    {h w : ℝ} (hh : |h| ≤ 1) (hw : |w| ≤ 1) (x u y v : ℝ) :
    0 ≤ row p q m M h w x u y v := by
  have corner (a b : ℝ) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) :
      0 ≤ row p q m M a b x u y v := by
    have e := ok.1 (x+a*y) 0 (a*b*u+b*v) 0
    have f := ok.2 (x-a*y) 0 (a*b*u-b*v) 0
    unfold form at e f
    unfold row
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> linarith only [e,f]
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  obtain ⟨wl,wu⟩ := abs_le.mp hw
  have pp := mul_nonneg (mul_nonneg (show 0 ≤ 1+h by linarith) (show 0 ≤ 1+w by linarith))
    (corner _ _ (.inl rfl) (.inl rfl))
  have pm := mul_nonneg (mul_nonneg (show 0 ≤ 1+h by linarith) (show 0 ≤ 1-w by linarith))
    (corner _ _ (.inl rfl) (.inr rfl))
  have mp := mul_nonneg (mul_nonneg (show 0 ≤ 1-h by linarith) (show 0 ≤ 1+w by linarith))
    (corner _ _ (.inr rfl) (.inl rfl))
  have mm := mul_nonneg (mul_nonneg (show 0 ≤ 1-h by linarith) (show 0 ≤ 1-w by linarith))
    (corner _ _ (.inr rfl) (.inr rfl))
  unfold row at *
  linarith only [pp,pm,mp,mm]

theorem weighted (d W : Axis) (f : Frame) (M : ℝ)
    (b0 : axisTest M (d 0) (d 1) (d 2) (W 0) (W 1) (W 2))
    (b1 : axisTest M (d 1) (d 0) (d 2) (W 1) (W 0) (W 2))
    (b2 : axisTest M (d 2) (d 0) (d 1) (W 2) (W 0) (W 1)) :
    0 ≤ ∑ i, W i * diagonal d f i := by
  have e0 := signed b0 f.corr f.drive (f.x 0) (f.u 0) (f.y 0) (f.v 0)
  have e1 := signed b1 f.corr f.drive (f.x 1) (f.u 1) (f.y 1) (f.v 1)
  have e2 := signed b2 f.corr f.drive (f.x 2) (f.u 2) (f.y 2) (f.v 2)
  have ex := congrArg (fun z : ℝ => 2*M*f.w*f.h*z) f.left
  have ey := congrArg (fun z : ℝ => 2*M*f.w*f.h*z) f.right
  simp [diagonal, rate, frame, K, L, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_three] at ex ey
  unfold row at e0 e1 e2
  linarith only [e0,e1,e2,ex,ey]

/-- The two permutation-invariant velocities require no differentiable
choice of singular vectors at repeated weights. -/
def speed (T : Axis) := -(T 0 + T 1 + T 2)/2
def moment (a b c : ℝ) (T : Axis) := a*T 0 + b*T 1 + c*T 2

def spin (s a b c : ℝ) : Axis := ![s+a,s+b,s+c]

def pair (a b c : ℝ) := a*b+a*c+b*c

end Mediation.Herald
