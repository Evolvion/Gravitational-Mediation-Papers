import Mediation.ScalarCeil
import Mediation.ScalarFloor

/-! Conservative use of an upper enclosure of the squared visibility.
The decrease of the denominator and of the allowed Fourier bound is
proved with all positivity hypotheses explicit. -/

noncomputable section
namespace Mediation.Planes.ScalarTest.Data
open Mediation.Cell (indices pop splineError)
set_option maxHeartbeats 2600000

theorem conservative {Z W E z w e κ o d : ℝ} (hz : z ≤ Z) (hw : w ≤ W) (hn : 0 ≤ w)
    (he : e ≤ E) (hp : 0 < e) (hd : 0 < κ-2*E*W) (hl : 0 < (κ-Z)/E-W)
    (test : o+d^2/(κ-2*E*W) ≤ (κ-Z)/E-W) :
    0 < κ-2*e*w ∧ o+d^2/(κ-2*e*w) ≤ (κ-z)/e-w := by
  have pe := hp.trans_le he
  have pos : 0 ≤ κ-Z := by
    have e' : 0 < (κ-Z)/E := by linarith only [hn,hw,hl]
    rw [lt_div_iff₀ pe,zero_mul] at e'
    exact e'.le
  have a : κ-2*E*W ≤ κ-2*e*w := by
    linarith only [mul_le_mul he hw hn pe.le]
  have b : (κ-Z)/E ≤ (κ-z)/e := by
    exact (div_le_div_of_nonneg_left pos hp he).trans
      (div_le_div_of_nonneg_right (by linarith only [hz]) hp.le)
  exact ⟨hd.trans_le a,by linarith only [test,b,hw,div_le_div_of_nonneg_left (sq_nonneg d) hd a]⟩

theorem target_eq (d : Data) (h I : ℚ) :
    (d.target h I : ℝ) = 1 - 3*(splineError h d.n + I) := by
  unfold target splineError
  push_cast
  ring

theorem den_eq (d : Data) (h I e : ℚ) :
    (d.den h I e : ℝ) = 1 - 3*(splineError h d.n + I) - 2*e*d.Wup := by
  rw [den,Rat.cast_sub,target_eq]
  push_cast
  rfl

theorem limit_eq (d : Data) (h I e : ℚ) :
    (d.limit h I e : ℝ) = (1 - 3*(splineError h d.n + I) - d.Zup)/e-d.Wup := by
  rw [limit,Rat.cast_sub,Rat.cast_div,Rat.cast_sub,target_eq]

def Uniform (d : Data) (low h I e : ℚ) : Prop :=
  ∀ ν : ℝ, (low:ℝ) ≤ ν →
    ‖spectrum d.n (middle d.n d.m) (O d.n d.F d.g) (2*ν)‖ +
      ‖spectrum d.n (indices d.m) (D d.n d.F d.g d.q) ν‖^2 / (d.den h I e:ℝ)
      ≤ (d.limit h I e:ℝ)

variable {d : Data} {low h I e : ℚ} {v : ℝ}

theorem Valid.to_real (w : d.Valid)
    (live : 0 < coherenceSq d.q v) (up : coherenceSq d.q v ≤ (e:ℝ))
    (hd : 0 < d.den h I e) (hl : 0 < d.limit h I e) (test : d.Uniform low h I e) :
    ScalarTest low h d.n d.m d.F d.g d.q v I := by
  refine ⟨w.step,w.f_off,fun _ hj => w.g_pos hj,w.g_total,live,?_⟩
  intro ν hν
  have a : 0 < (d.den h I e:ℝ) := by exact_mod_cast hd
  have b : 0 < (d.limit h I e:ℝ) := by exact_mod_cast hl
  have t := test ν hν
  rw [den_eq] at a t
  rw [limit_eq] at b t
  exact conservative w.Z_le w.W_le d.scalar_W_pos up live a b t

theorem Valid.checked (w : d.Valid)
    (live : 0 < coherenceSq d.q v) (up : coherenceSq d.q v ≤ (e:ℝ))
    (hd : 0 < d.den h I e) (hl : 0 < d.limit h I e) (test : d.Uniform low h I e) :
    Cell.Checked low h d.n d.m d.F d.q v I :=
  (w.to_real live up hd hl test).checked

end Mediation.Planes.ScalarTest.Data
