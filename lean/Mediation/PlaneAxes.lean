import Mediation.PlaneExtremal
import Mediation.Exclusion

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Orthogonality of the two axes and the exact projected norm.
The remaining scale coefficients enter only through a unit circle. -/

def Perp (x y : Axis) : Prop :=
  x.z*y.z + x.w.re*y.w.re + x.w.im*y.w.im = 0

theorem Axis.cart (x : Axis) : x.z^2 + x.w.re^2 + x.w.im^2 = 1 := by
  have hh := x.unit
  rw [Complex.sq_norm,Complex.normSq_apply] at hh
  linarith only [hh]

theorem Perp.norm {x y : Axis} (ho : Perp x y) :
    ‖(x.z:ℂ)*x.w+(y.z:ℂ)*y.w‖^2 =
      (x.z^2+y.z^2)*(1-(x.z^2+y.z^2)) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  unfold Perp at ho
  linear_combination x.z^2*x.cart + y.z^2*y.cart + 2*x.z*y.z*ho

theorem Perp.bound {x y : Axis} (ho : Perp x y) : x.z^2+y.z^2 ≤ 1 := by
  by_contra! h
  exact (mul_neg_of_pos_of_neg (zero_lt_one.trans h) (sub_neg.mpr h)).not_ge
    (ho.norm ▸ sq_nonneg _)

theorem spin_pair (a b : Axis) :
    ∃ (r s : ℝ) (x y : Axis), r^2+s^2=1 ∧
      a.spin+b.spin = (2*r) • x.spin ∧ a.spin-b.spin = (2*s) • y.spin ∧
      (r = 0 ∨ s = 0 ∨ Perp x y) := by
  obtain ⟨r,x,_,hr,h₀,h₁⟩ := direction (a.z+b.z) (a.w+b.w)
  obtain ⟨s,y,_,hs,h₂,h₃⟩ := direction (a.z-b.z) (a.w-b.w)
  refine ⟨r/2,s/2,x,y,?_,?_,?_,?_⟩
  · simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im] at hr hs
    linarith only [hr,hs,a.cart,b.cart]
  · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),← polar_eq,← h₀,← h₁]
    ext i j
    cases i <;> cases j <;> simp [Axis.spin,polar]
    ring
  · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),← polar_eq,← h₂,← h₃]
    ext i j
    cases i <;> cases j <;> simp [Axis.spin,polar]
    ring
  · by_cases hp : r=0
    · exact Or.inl (by simp [hp])
    by_cases hq : s=0
    · exact Or.inr (Or.inl (by simp [hq]))
    refine Or.inr (Or.inr ?_)
    unfold Perp
    apply (mul_left_cancel₀ (mul_ne_zero hp hq))
    have hc : (a.z+b.z)*(a.z-b.z)+(a.w+b.w).re*(a.w-b.w).re+
        (a.w+b.w).im*(a.w-b.w).im = 0 := by
      simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
      linear_combination a.cart - b.cart
    rw [h₀,h₁,h₂,h₃,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
      Complex.re_ofReal_mul,Complex.im_ofReal_mul] at hc
    linear_combination hc

variable {β : Type} [Fintype β]

omit [Fintype β] in
theorem bell_sides (A B : Sq Bool) (L R : Sq β) :
    bell A B L R = (A+B) ⊗ₖ L + (A-B) ⊗ₖ R := by
  rw [bell,kronecker_add,sub_right,add_kronecker,sub_left]
  abel

theorem axes_bound [DecidableEq β] {L R : Sq β} {ρ : Pair Bool β}
    (hl : Binary L) (hr : Binary R) (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (h : ∀ x y : Axis, Perp x y →
      expectation ρ (x.spin ⊗ₖ L)^2 + expectation ρ (y.spin ⊗ₖ R)^2 ≤ 1) (a b : Axis) :
    |expectation ρ (bell a.spin b.spin L R)| ≤ 2 := by
  obtain ⟨r,s,x,y,hu,h₁,h₂,h₃⟩ := spin_pair a b
  rcases h₃ with hz|hz|ho
  · rw [hz,mul_zero,zero_smul] at h₁
    have hh := eq_neg_of_add_eq_zero_left h₁
    apply commute a.binary b.binary hl hr _ hp ht
    rw [hh,neg_mul,mul_neg]
  · rw [hz,mul_zero,zero_smul,sub_eq_zero] at h₂
    exact commute a.binary b.binary hl hr (by rw [h₂]) hp ht
  rw [bell_sides,h₁,h₂,smul_kronecker,smul_kronecker,exp_add_pair,exp_smul,exp_smul,
    mul_assoc,mul_assoc,← mul_add]
  exact Mediation.Exclusion.chsh (h x y ho) hu

end Mediation.Planes
