import Mediation.Fit

noncomputable section
namespace Mediation.Fit
open Mediation.Record

set_option maxHeartbeats 1300000

def gauge (a b c d : ℝ) (u v : ℂ) : Four := ⟨a,↑b*v,↑c*u,↑d*u*v⟩

theorem coordinates (a b c d : ℝ) (u v : ℂ)
    (hu : u.re^2+u.im^2=1) (hv : v.re^2+v.im^2=1) :
    let z := gauge a b c d u v
    (mA z).re = 2*(a*c+b*d)*u.re ∧ (nA z).im = 2*(a*c-b*d)*u.im ∧
    (nB z).im = 2*(a*b-c*d)*v.im ∧ (mB z).re = 2*(a*b+c*d)*v.re := by
  simp [mA,mB,nA,nB,gauge,Complex.mul_re,Complex.mul_im]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [congrArg (fun w : ℝ => b*d*u.re*w) hv]
  · linarith only [congrArg (fun w : ℝ => b*d*u.im*w) hv]
  · linarith only [congrArg (fun w : ℝ => c*d*v.im*w) hu]
  · linarith only [congrArg (fun w : ℝ => c*d*v.re*w) hu]

theorem actual_factors (a b c d : ℝ) (u v : ℂ) (hn : a^2+b^2+c^2+d^2=1)
    (hu : u.re^2+u.im^2=1) (hv : v.re^2+v.im^2=1) :
    let z := gauge a b c d u v
    ∃ P X Y : ℝ, factors (mA z).re (nA z).im (nB z).im (mB z).re P X Y (u.re^2) (v.im^2) ∧
       P*(X-Y)=16*a*b*c*d := by
  intro z
  obtain ⟨ha,hb,hc,hd⟩ := coordinates a b c d u v hu hv
  unfold z
  rw [ha,hb,hc,hd]
  let P := 4*(a^2+d^2)*(b^2+c^2)
  have hp : 0 ≤ P := by unfold P; positivity
  have hp' : P ≤ 1 := by
    unfold P
    linarith only [sq_nonneg (a^2+d^2-(b^2+c^2)),congrArg (fun w : ℝ => w^2) hn]
  have h1 : (2*(a*c+b*d))^2+(2*(a*b-c*d))^2=P := by unfold P; ring
  have h2 : (2*(a*c-b*d))^2+(2*(a*b+c*d))^2=P := by unfold P; ring
  have choose (x y : ℝ) (he : x^2+y^2=P) :
      ∃ U : ℝ, 0 ≤ U ∧ U ≤ 1 ∧ P*U=x^2 ∧ P*(1-U)=y^2 := by
    rcases hp.eq_or_lt with hz|hh
    · exact ⟨0,le_rfl,zero_le_one,by nlinarith [sq_nonneg y],by nlinarith [sq_nonneg x]⟩
    refine ⟨x^2/P,by positivity,(div_le_iff₀ hh).mpr (by nlinarith),
      mul_div_cancel₀ _ hh.ne',?_⟩
    rw [mul_sub,mul_one,mul_div_cancel₀ _ hh.ne']
    linarith only [he]
  obtain ⟨X,hX,hX',hX1,hX2⟩ := choose _ _ h1
  obtain ⟨Y,hY,hY',hY1,hY2⟩ := choose _ _ h2
  refine ⟨P,X,Y,⟨hp,hp',hX,hX',hY,hY',sq_nonneg _,by nlinarith [sq_nonneg u.im],
    sq_nonneg _,by nlinarith [sq_nonneg v.re],?_⟩,?_⟩
  · rw [hX1,hY1,hX2,hY2,show 1-u.re^2=u.im^2 by linarith only [hu],
        show 1-v.im^2=v.re^2 by linarith only [hv]]
    simp only [mul_pow,and_self]
  · rw [mul_sub,hX1,hY1]
    ring

end Mediation.Fit
