import Mediation.PlaneEnergy

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Sufficient determinant test of Paper II. The cross term is
bounded on the full spin plane before maximizing in the tilt.
The criterion is homogeneous and does not divide by a population. -/

namespace Mixture
variable (m : Mixture)

def D := exp (-m.h)*|m.a-m.b|+m.R*m.J

theorem D_nonneg : 0 ≤ m.D := add_nonneg
  (mul_nonneg (exp_pos _).le (abs_nonneg _)) (mul_nonneg m.R_nn m.J_nn)

theorem D_le : m.D ≤ exp (-m.h)+m.R*m.J :=
  add_le_add_left (mul_le_of_le_one_right (exp_pos _).le m.diff_le) _

def Accepts (V : ℝ) : Prop :=
  V^2 ≤ m.J ∧ 0 ≤ 1-2*m.R*V^2 ∧
    V^2 * m.D^2 ≤ (m.J-V^2)*(1-2*m.R*V^2)

theorem determinant {V r C P G : ℝ} (hd : m.Accepts V)
    (hr : r^2 = m.R*V^2) (hc : 0 ≤ C) (hc' : C ≤ 1)
    (hg : G^2=C*(1-C)) (hp : |P| ≤ m.D*G) :
    C*(1-m.R*m.J) + r^2*(2-C) + 2*r*P ≤ 1 := by
  let A := C*m.R*(m.J-V^2)
  let B := (1-C)*(1-2*m.R*V^2)
  have ha : 0 ≤ A := mul_nonneg (mul_nonneg hc m.R_nn) (sub_nonneg.mpr hd.1)
  have hb : 0 ≤ B := mul_nonneg (sub_nonneg.mpr hc') hd.2.1
  have he : (r*P)^2 ≤ A*B := by
    calc
      _ = r^2*|P|^2 := by rw [mul_pow,sq_abs]
      _ ≤ r^2*(m.D*G)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) hp 2) (sq_nonneg _)
      _ = m.R*C*(1-C)*(V^2*m.D^2) := by rw [mul_pow,hr,hg]; ring
      _ ≤ m.R*C*(1-C)*((m.J-V^2)*(1-2*m.R*V^2)) :=
        mul_le_mul_of_nonneg_left hd.2.2 (mul_nonneg (mul_nonneg m.R_nn hc) (sub_nonneg.mpr hc'))
      _ = A*B := by unfold A B; ring
  have hh : 2*r*P ≤ A+B := by
    apply le_of_sq_le_sq _ (add_nonneg ha hb)
    nlinarith only [he,sq_nonneg (A-B)]
  unfold A B at hh
  linear_combination hh + (2-C)*hr

theorem sufficient {V k e f : ℝ} (hk : k*V^2 ≤ m.J) (hk' : 1 ≤ k)
    (he : m.D ≤ e) (hf : f ≤ 1-2*m.R*V^2) (hf' : 0 ≤ f)
    (ht : e^2 ≤ (k-1)*f) : m.Accepts V := by
  have hd := m.D_nonneg
  refine ⟨(le_mul_of_one_le_left (sq_nonneg V) hk').trans hk, hf'.trans hf,?_⟩
  apply (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hd he 2).trans ht) (sq_nonneg V)).trans
  rw [← mul_assoc]
  exact mul_le_mul (by linarith only [hk]) hf hf'
    (sub_nonneg.mpr ((le_mul_of_one_le_left (sq_nonneg V) hk').trans hk))

end Mixture

variable {β : Type} [Fintype β] [DecidableEq β]

theorem Orbit.det_test (o : Orbit β) (m : Mixture) {V : ℝ}
    (hw : 2*m.h ≤ o.ω) (hd : m.Accepts V) {L R : Sq β} (hl : Binary L) (hr : Binary R)
    {x y : Axis} (ho : Perp x y) :
    o.corr L x m.h m.a m.b (2*√(m.a*m.b)*V)^2 +
      o.corr R y m.h m.a m.b (2*√(m.a*m.b)*V)^2 ≤ 1 := by
  apply (o.energy_pair m hl hr x y _).trans
  refine m.determinant hd ?_ (by positivity) ho.bound ho.norm (o.interference_bound m _ hw)
  rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg m.ha m.hb),Mixture.R]
  ring

theorem two_axis {h V : ℝ} (hh : 0 < h) (hd : ∀ m : Mixture, m.h=h → m.Accepts V) :
    TwoAxis h (2*h) V := by
  intro β _ _ o hw a b ha hb ht L R hl hr x y ho
  let m : Mixture := ⟨h,a,b,hh,ha,hb,ht⟩
  exact o.det_test m hw (hd _ rfl) hl hr ho

theorem raw_det {C D : ℝ} (hc : 1 ≤ C) (hd : 0 ≤ D) (r : Run)
    (hh : 0 < scaleH r.loc C)
    (h : ∀ m : Mixture, m.h = scaleH r.loc C → m.Accepts (exp (-(C*D)*m.h))) :
    |score r C D| ≤ 2 := by
  apply raw_axes hc hd _ hh
  rw [scale_decay (zero_lt_one.trans_le hc),← neg_mul]
  exact two_axis hh (fun m he => by simpa only [he] using h m he)

end Mediation.Planes
