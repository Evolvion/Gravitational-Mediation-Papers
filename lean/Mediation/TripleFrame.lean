import Mediation.PlaneCheck

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Rotate any two orthogonal spin directions in their own plane.
One new axis is transverse and the other is a combination of the
longitudinal direction and a quarter turn of the first. -/

structure Frame (x y : Axis) where
  u : ℝ
  v : ℝ
  w : ℂ
  s : ℝ
  c : ℝ
  rotate : u^2+v^2 = 1
  unit : ‖w‖ = 1
  tilt : s^2+c^2 = 1
  first : x.z = -v*s
  second : y.z = u*s
  firstW : x.w = u*w-v*(c*(Complex.I*w))
  secondW : y.w = v*w+u*(c*(Complex.I*w))

theorem turn (x y : Axis) :
    ∃ (u v s : ℝ), u^2+v^2 = 1 ∧ x.z = -v*s ∧ y.z = u*s := by
  let s := √(x.z^2+y.z^2)
  have he : s^2 = x.z^2+y.z^2 := Real.sq_sqrt (by positivity)
  by_cases hz : s = 0
  · have hx : x.z = 0 := by nlinarith only [hz,he,sq_nonneg y.z]
    have hy : y.z = 0 := by nlinarith only [hz,he,sq_nonneg x.z]
    exact ⟨1,0,0,by norm_num,by simp [hx],by simp [hy]⟩
  refine ⟨y.z/s,-x.z/s,s,?_,?_,?_⟩
  · rw [div_pow,div_pow,neg_sq,← add_div,add_comm,← he,div_self (pow_ne_zero _ hz)]
  · field_simp
  · field_simp

theorem turn_length {x y : Axis} (ho : Perp x y) (a b : ℝ) :
    (a*x.z+b*y.z)^2 + ‖(a:ℂ)*x.w+(b:ℂ)*y.w‖^2 = a^2+b^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  unfold Perp at ho
  linear_combination a^2*x.cart + b^2*y.cart + 2*a*b*ho

theorem turn_orth {x y : Axis} (ho : Perp x y) (a b : ℝ) :
    (a*x.z+b*y.z)*(-b*x.z+a*y.z) +
    (conj ((a:ℂ)*x.w+(b:ℂ)*y.w)*((-b:ℂ)*x.w+(a:ℂ)*y.w)).re = 0 := by
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.mul_im,Complex.add_re,
    Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im]
  unfold Perp at ho
  linear_combination -(a*b)*x.cart + a*b*y.cart + (a^2-b^2)*ho

theorem frame_exists {x y : Axis} (ho : Perp x y) : Nonempty (Frame x y) := by
  obtain ⟨u,v,s,hu,hx,hy⟩ := turn x y
  let w := (u:ℂ)*x.w + v*y.w
  let t := (-v:ℂ)*x.w + u*y.w
  have hw : u*x.z+v*y.z=0 := by rw [hx,hy]; ring
  have ht : -v*x.z+u*y.z=s := by
    rw [hx,hy]
    linear_combination s*hu
  have hw' : ‖w‖ = 1 := by
    have hh := turn_length ho u v
    rw [hw,hu] at hh
    change 0^2+‖w‖^2 = 1 at hh
    nlinarith only [hh,norm_nonneg w]
  have ht' : s^2 + ‖t‖^2 = 1 := by
    have hh := turn_length ho (-v) u
    rw [ht,Complex.ofReal_neg,neg_sq,add_comm (v^2),hu] at hh
    exact hh
  have hz : (conj w*t).re = 0 := by
    have hh := turn_orth ho u v
    rw [hw,zero_mul,zero_add] at hh
    exact hh
  let c := (conj w*t).im
  have he : t = c*(Complex.I*w) := by
    have h₁ : conj w*t = c*Complex.I := by
      apply Complex.ext <;> simp [hz,c]
    have h₂ : w*conj w = 1 := by rw [Complex.mul_conj,← Complex.sq_norm,hw']; simp
    rw [← mul_assoc,← h₁,mul_right_comm,mul_comm (conj w),h₂,one_mul]
  have hs : s^2+c^2 = 1 := by
    rw [he,norm_mul,norm_mul,Complex.norm_I,hw',one_mul,mul_one,Complex.norm_real,
      Real.norm_eq_abs,sq_abs] at ht'
    exact ht'
  refine ⟨⟨u,v,w,s,c,hu,hw',hs,hx,hy,?_,?_⟩⟩
  · rw [← he]
    unfold t w
    have hk : (u:ℂ)^2+(v:ℂ)^2=1 := by exact_mod_cast hu
    linear_combination -x.w*hk
  · rw [← he]
    unfold t w
    have hk : (u:ℂ)^2+(v:ℂ)^2=1 := by exact_mod_cast hu
    linear_combination -y.w*hk

end Mediation.Planes
