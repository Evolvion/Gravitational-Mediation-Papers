import Mediation.ScalarNormalize

/-! The two Fourier arrays are rounded down in units of 1/Q.
The second numerator is signed. Both estimates hold on the exact
finite ranges used by the spectrum calculation. -/

noncomputable section
namespace Mediation.Planes.ScalarTest.Data
open Mediation.Cell (indices pop splineError)
set_option maxHeartbeats 2600000

variable {d : Data} {j : ℤ}

theorem Valid.O_eq (w : d.Valid) (hj : j ∈ middle d.n d.m) :
    O d.n d.F d.g j =
      ((↑(2*d.scale*d.f j*d.f (j-d.n)*d.t j):ℝ) /
        ↑(d.Q*(d.t j+d.t (j+d.n))*(d.t (j-d.n)+d.t j))) / d.Q := by
  rw [O,g,share,share,sub_add_cancel]
  push_cast
  have p := w.Qpos
  have s := w.scale_pos
  have t := w.pos _ (mid_sub w.step d.m hj)
  field_simp

theorem Valid.D_eq (w : d.Valid) (hj : j ∈ indices d.m) :
    D d.n d.F d.g d.q j =
      ((↑(((d.scale*d.f j:ℕ):ℤ)*(d.zInt j+d.zInt (j+d.n))):ℝ) /
        ↑(d.Q*d.sumSq*(d.t j+d.t (j+d.n)))) / d.Q := by
  rw [D,share,w.signed,w.signed]
  push_cast
  have p := w.Qpos
  have t := w.pos _ (left_sub w.step d.m hj)
  have s := w.sum_pos
  field_simp

theorem Valid.O_error (w : d.Valid) (j : ℤ) (hj : j ∈ middle d.n d.m) :
    |O d.n d.F d.g j - (d.Oint d.scale j:ℝ)/d.Q| ≤ 1/(d.Q:ℝ) := by
  have p := w.Qpos
  have t := w.pos _ (mid_sub w.step d.m hj)
  rw [w.O_eq hj,Oint]
  exact floor_nat _ (by positivity) p

theorem Valid.D_error (w : d.Valid) (j : ℤ) (hj : j ∈ indices d.m) :
    |D d.n d.F d.g d.q j - (d.Dint d.scale j:ℝ)/d.Q| ≤ 1/(d.Q:ℝ) := by
  have p := w.Qpos
  have t := w.pos _ (left_sub w.step d.m hj)
  have s := w.sum_pos
  rw [w.D_eq hj,Dint]
  exact floor_real _ (by positivity) p

end Mediation.Planes.ScalarTest.Data
