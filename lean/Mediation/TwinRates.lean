import Mediation.ExclusionRates

/-! Symmetric-extension rates. Write h=K²/(2C) and d=D K²/2.
Two elementary posterior couplings give the alternatives below.
The short interval actually works at the rounded-down mismatch 0.1475.
-/

noncomputable section
namespace Mediation.Twin
open Real
set_option maxHeartbeats 3200000


def Accept (capped : Bool) (z V : ℝ) :=
  if capped then z ≤ 1/3 ∧ V^2 ≤ 4*z*(1-z)
  else V^2*(1+z)^2 ≤ 4*z

def Feasible (h d : ℝ) := h/2 ≤ d ∨ (h ≤ 5/3 ∧ 0.1475*h ≤ d)

theorem half_rate {h d : ℝ} (hh : 0 ≤ h) (hd : h/2 ≤ d) :
    Accept false (exp (-h)) (exp (-d)) := by
  have he : exp (-h) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hv : exp (-d)^2 ≤ exp (-h) := by
    rw [sq,← exp_add]
    exact exp_le_exp.mpr (by linarith)
  exact (mul_le_mul_of_nonneg_right hv (sq_nonneg _)).trans (by
    linarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0≤1+exp (-h)) (by linarith : 1+exp (-h) ≤ 2) 2)
      (exp_pos (-h)).le])

theorem small_rate {h d : ℝ} (hh : 0 ≤ h) (hr : h ≤ 7/6) (hd : 0.1475*h ≤ d) :
    Accept false (exp (-h)) (exp (-d)) := by
  have hv : exp (-d)*cosh (h/2) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq _) (exp_pos (-d)).le).trans
    rw [← exp_add,exp_le_one_iff]
    nlinarith
  have he : 1+exp (-h) = 2*exp (-(h/2))*cosh (h/2) := by
    rw [cosh_eq]
    have h₁ : exp (-(h/2))*exp (h/2) = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
    have h₂ : exp (-(h/2))*exp (-(h/2)) = exp (-h) := by rw [← exp_add]; congr 1; ring
    linarith only [h₁,h₂]
  change exp (-d)^2*(1+exp (-h))^2 ≤ 4*exp (-h)
  rw [he]
  have hs : exp (-(h/2))^2 = exp (-h) := by rw [sq,← exp_add]; congr 1; ring
  have hu := pow_le_pow_left₀ (mul_nonneg (exp_pos _).le (cosh_pos _).le) hv 2
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (exp (-(h/2)))),hs]

private theorem sqExp {x b : ℝ} (hb : exp x ≤ b) : exp (x+x) ≤ b^2 := by
  rw [exp_add,← sq]
  exact pow_le_pow_left₀ (exp_pos x).le hb _

private theorem left_v : exp (0.705*(7/6)) ≤ 2.28 := by
  have hh := (abs_le.mp (exp_bound (x:=0.705*(7/6)) (by norm_num) (n:=11) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh ⊢
  linarith only [hh]

private theorem left_z : exp (-(7/6)) ≤ 0.312 := by
  have hh := (abs_le.mp (exp_bound (x:=-(7/12)) (by norm_num) (n:=11) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  have he := sqExp (show exp (-(7/12)) ≤ 0.5585 by linarith only [hh])
  norm_num at he ⊢
  linarith only [he]

private theorem right_v : exp (0.705*(5/3)) ≤ 3.239 := by
  have hh := (abs_le.mp (exp_bound (x:=0.705*(5/6)) (by norm_num) (n:=11) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  have he := sqExp (show exp (0.705*(5/6)) ≤ 1.7996 by norm_num; linarith only [hh])
  norm_num at he ⊢
  linarith only [he]

private theorem right_z : exp (-(5/3)) ≤ 0.189 := by
  have hh := (abs_le.mp (exp_bound (x:=-(5/6)) (by norm_num) (n:=11) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  have he := sqExp (show exp (-(5/6)) ≤ 0.4347 by linarith only [hh])
  norm_num at he ⊢
  linarith only [he]

theorem chord {h : ℝ} (hl : 7/6 ≤ h) (hr : h ≤ 5/3) :
    exp (0.705*h) + 4*exp (-h) ≤ 4 := by
  let a := 2*(5/3-h)
  let b := 2*(h-7/6)
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : 0 ≤ b := by unfold b; linarith
  have hs : a+b=1 := by unfold a b; ring
  have f (x y : ℝ) : exp (a*x+b*y) ≤ a*exp x+b*exp y :=
    convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hs
  have he := f (0.705*(7/6)) (0.705*(5/3))
  have hz := f (-(7/6)) (-(5/3))
  rw [show a*(0.705*(7/6))+b*(0.705*(5/3))=0.705*h by unfold a b; ring] at he
  rw [show a* -(7/6)+b* -(5/3)= -h by unfold a b; ring] at hz
  linarith only [he,hz,hs,ha,hb,mul_le_mul_of_nonneg_left left_v ha,
    mul_le_mul_of_nonneg_left left_z ha,mul_le_mul_of_nonneg_left right_v hb,
    mul_le_mul_of_nonneg_left right_z hb]

theorem capped_rate {h d : ℝ} (hl : 7/6 ≤ h) (hr : h ≤ 5/3) (hd : 0.1475*h ≤ d) :
    Accept true (exp (-h)) (exp (-d)) := by
  refine ⟨?_,?_⟩
  · exact (exp_le_exp.mpr (neg_le_neg hl)).trans (by linarith only [left_z])
  · have hh := mul_le_mul_of_nonneg_left (chord hl hr) (exp_pos (-h)).le
    rw [sq,← exp_add]
    apply le_trans (b:=exp (-h+0.705*h))
    · exact exp_le_exp.mpr (by linarith)
    rw [exp_add]
    linarith only [hh]

theorem feasible {h d : ℝ} (hh : 0≤h) (hf : Feasible h d) :
    ∃ b, Accept b (exp (-h)) (exp (-d)) := by
  rcases hf with hd|⟨hr,hd⟩
  · exact ⟨false,half_rate hh hd⟩
  rcases le_total h (7/6) with hs|hs
  · exact ⟨false,small_rate hh hs hd⟩
  · exact ⟨true,capped_rate hs hr hd⟩

end Mediation.Twin
