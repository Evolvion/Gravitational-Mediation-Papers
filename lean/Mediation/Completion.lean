import Mediation.Projection

/-! Full channel identities. The vector statements are algebraic for arbitrary
complex amplitudes. The rank-one boundary statements use the scalar
orthogonal-complement coefficient and the normalized parity masses. -/
noncomputable section
namespace Mediation.Record
open ComplexConjugate
set_option maxHeartbeats 1800000

def xx (z : Four) : ℝ := 2*((conj z.a*z.d).re+(conj z.b*z.c).re)
def yy (z : Four) : ℝ := 2*((conj z.b*z.c).re-(conj z.a*z.d).re)
def f2 (z : Four) : ℝ :=
  (mA z).re^2+(nA z).im^2+(nB z).im^2+(mB z).re^2

theorem double_flip (z : Four) :
    (mA z).re * (mB z).re + (nA z).im * (nB z).im =
    mass z * xx z + (evenMass z - oddMass z) * yy z := by
  simp [xx, yy, mA, mB, nA, nB, mass, evenMass, oddMass, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]
  ring

theorem four_norm (z : Four) :
    f2 z = 4*evenMass z*oddMass z + xx z ^ 2 - yy z ^ 2 := by
  simp [f2,xx,yy,mA,mB,nA,nB,evenMass,oddMass,Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]
  ring

theorem balanced_double (z : Four) (he : evenMass z=1/2) (ho : oddMass z=1/2) :
    (mA z).re * (mB z).re + (nA z).im * (nB z).im = xx z ∧
    yy z ^ 2 = 1+xx z ^ 2-f2 z := by
  have a := double_flip z
  have b := four_norm z
  rw [mass, he, ho] at a
  rw [he,ho] at b
  constructor <;> linarith

theorem restore_phase (g x y c s p q r t w : ℝ)
    (hc : c^2+s^2=1) (hp : g*p=x*c) (hq : g*q=y*c)
    (hr : g*r= -x*s) (ht : g*t= -y*s) (hw : w=p*q+r*t) :
    g^2*w=x*y := by
  calc g^2*w = (g*p)*(g*q)+(g*r)*(g*t) := by rw [hw]; ring
       _ = x*y*(c^2+s^2) := by rw [hp,hq,hr,ht]; ring
       _ = x*y := by rw [hc,mul_one]

/-- Row data in the k and k-perpendicular directions.
(a,b) is the action of S on k, (e,f) is its action on the other axis. -/
theorem orthogonal_entry {x y e f : ℝ} (h : x^2+y^2=1) (g : x*e+y*f=0) :
    e=y*(y*e-x*f) ∧ f= -x*(y*e-x*f) := by
  constructor
  · linear_combination -e*h+x*g
  · linear_combination -f*h+y*g

theorem exposure {x y a b e f E O : ℝ} (h : x^2+y^2=1)
    (hp : a^2+b^2 ≤ 4*E*O) (hm : E+O=1)
    (hr : (x*a+y*b)^2+(x*e+y*f)^2 ≤ 1) (hs : x*a+y*b=1) :
    a=x ∧ b=y ∧ E=1/2 ∧ O=1/2 ∧ x*e+y*f=0 := by
  have q : (a-x)^2+(b-y)^2+(E-O)^2 ≤ 0 := by
    linarith only [hp,h,hs,congrArg (fun z : ℝ => z^2) hm]
  have z : a=x := by nlinarith only [q,sq_nonneg (b-y),sq_nonneg (E-O)]
  have w : b=y := by nlinarith only [q,sq_nonneg (a-x),sq_nonneg (E-O)]
  have m : E=O := by nlinarith only [q,sq_nonneg (a-x),sq_nonneg (b-y)]
  rw [hs] at hr
  refine ⟨z,w,by linarith,by linarith,?_⟩
  nlinarith only [hr]

theorem boundary_squares {x y t : ℝ} (hu : x^2+y^2=1) :
    ((x+t*y)*(y+t*x)+(x-t*y)*(y-t*x))/2 = x*y*(1+t^2) ∧
    ((x+t*y)^2+(x-t*y)^2+(y-t*x)^2+(y+t*x)^2)/2=1+t^2 ∧
    (x*y*(1+t^2))^2-t^2 = (x^2-y^2*t^2)*(y^2-x^2*t^2) := by
  refine ⟨by ring,?_,?_⟩
  · linear_combination (1+t^2)*hu
  · linear_combination t^2*(x^2+y^2+1)*hu

theorem gaussian_slice {x y z v : ℝ} (h : x^2+y^2=1) (hz : 0 ≤ z)
    (hw : (x*y*(1+z))^2-v^2=x^2*y^2) :
    (x^2*z ≤ y^2 ∧ v^2 ≤ (x^2-y^2*z)*(y^2-x^2*z)) ↔ z ≤ x^2*y^2 := by
  have he : (x^2-y^2*z)*(y^2-x^2*z) = (x*y*(1+z))^2-z := by
    linear_combination -z*(x^2+y^2+1)*h
  rw [he]
  refine ⟨fun p => by linarith [p.2], fun p => ⟨?_,by linarith⟩⟩
  have hx : x^2 ≤ 1 := by linarith [sq_nonneg y]
  calc
    x^2*z ≤ 1*z := mul_le_mul_of_nonneg_right hx hz
    _ ≤ 1*y^2 := by have := mul_le_mul_of_nonneg_right hx (sq_nonneg y); linarith
    _ = y^2 := one_mul _


/-- Precision bound in the normalized two-dimensional coordinates.
Here a,b are the first column in the rotated basis. -/
theorem robust_double {x y a b e f r v δ w : ℝ} (hx : 0 < x)
    (hy : 0 ≤ y) (hu : x^2+y^2=1) (hd : 0 ≤ δ)
    (ha : a^2+b^2 ≤ 1) (hl : (a-x)^2+(b-y)^2 ≤ δ^2)
    (h1 : |x*e+y*f| ≤ δ) (hf : |f| ≤ 1) (hf' : |f| ≤ y+δ)
    (hr : |r| ≤ δ) (hv : |v| ≤ 1) (hw : a*b-e*f=w+r*v) :
    x*w ≤ y+(2*x+1+y+y^2)*δ := by
  have hh : (a+x)^2+(b+y)^2 ≤ 4 := by
    linarith only [ha,hu,sq_nonneg (a-x),sq_nonneg (b-y)]
  have he : a*b-x*y ≤ δ := by
    apply le_of_sq_le_sq _ hd
    linarith only [mul_le_mul hh hl (by positivity) (by norm_num),
      sq_nonneg ((a+x)*(a-x)-(b+y)*(b-y))]
  have hh' : f^2 ≤ y^2+(1+y)*δ := by
    have := mul_le_mul (show |f|-y ≤ δ by linarith) (show |f|+y ≤ 1+y by linarith)
      (by positivity) hd
    linarith only [this,sq_abs f]
  have hp : |(x*e+y*f)*f| ≤ δ := by
    rw [abs_mul]
    simpa using mul_le_mul h1 hf (abs_nonneg f) hd
  have he' : -x*e*f ≤ y^3+(1+y+y^2)*δ := by
    linarith only [neg_le_abs ((x*e+y*f)*f),hp,mul_le_mul_of_nonneg_left hh' hy]
  have hv' : |r*v| ≤ δ := by
    rw [abs_mul]
    simpa using mul_le_mul hr hv (abs_nonneg v) hd
  have hm : w ≤ x*y+δ-e*f+δ := by linarith only [neg_le_abs (r*v),hv',hw,he]
  linarith only [mul_le_mul_of_nonneg_left hm hx.le,he',
    congrArg (fun z : ℝ => y*z) hu]

theorem precision_example {H δ w : ℝ} (ht : 0.9999992 ≤ H)
    (hd : δ^2 ≤ 2*(1-H)) (hw : 0.2963 ≤ w) :
    7/25+(2*(24/25)+1+7/25+(7/25)^2)*δ < (24/25)*w := by
  have h : δ ≤ 0.00127 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [ht,hd]
  linarith only [hw,h]

theorem correlated_margin {A B c : ℝ} (ha : 0.0408 ≤ A) (hb : 1.25 ≤ B)
    (hc : 1+(9/20)^2/2+(9/20)^4/24 ≤ c) :
    (9/20)^2 < 4*A*B ∧ 0.29647 < (168/625)*c ∧ (7:ℝ)/24 < 0.29647 := by
  have h := mul_le_mul ha hb (by norm_num) (by linarith)
  exact ⟨by linarith only [h],by linarith only [hc],by norm_num⟩

end Mediation.Record
