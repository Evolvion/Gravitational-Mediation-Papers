import Mediation.ScalarNormalize

/-! Exact conversion of the two integer ceiling sums for Z and W to
real upper bounds. Each quotient is rounded before the common scale
factor is divided out. -/

noncomputable section
namespace Mediation.Planes.ScalarTest.Data
open Mediation.Cell (indices pop splineError)
set_option maxHeartbeats 2600000

variable {d : Data} {j : ℤ}

theorem Valid.Zterm (w : d.Valid) (hj : j ∈ grid d.n d.m) :
    z d.n d.F d.q j ^ 2/d.g j ≤
      (ceilQuot (d.scale*(d.zInt j).natAbs^2) (d.t j):ℝ) /
        ((d.Q:ℝ)^2*(d.sumSq:ℝ)^2) := by
  have l := ceilQuot_real (d.scale*(d.zInt j).natAbs^2) (w.pos _ hj)
  rw [Nat.cast_mul,Nat.cast_pow,abs_square_cast] at l
  apply le_trans _ (div_le_div_of_nonneg_right l (by positivity))
  rw [w.signed,g,Nat.cast_mul]
  have s := w.scale_pos
  have k := w.Qpos
  have t := w.pos _ hj
  have p := w.sum_pos
  field_simp
  exact le_rfl

theorem Valid.Wterm (w : d.Valid) (hj : j ∈ indices d.m) :
    d.F j * edge d.n d.F d.g j ≤
      (ceilQuot (d.scale*d.f j^2) (d.t j+d.t (j+d.n)):ℝ) / (d.Q:ℝ)^2 := by
  have l := ceilQuot_real (d.scale*d.f j^2) (w.edge_pos hj)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add] at l
  apply le_trans _ (div_le_div_of_nonneg_right l (by positivity))
  rw [share,F]
  have k := w.Qpos
  have t := w.pos _ (left_sub w.step d.m hj)
  field_simp
  exact le_rfl

theorem Valid.Z_le (w : d.Valid) : Z d.n d.m d.F d.g d.q ≤ (d.Zup:ℝ) := by
  rw [Z,Zup,Znum,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,Nat.cast_sum,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Finset.sum_div]
  exact Finset.sum_le_sum (fun _ hj => w.Zterm hj)

theorem Valid.W_le (w : d.Valid) : W d.n d.m d.F d.g ≤ (d.Wup:ℝ) := by
  rw [W,Wup,Wnum,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,Nat.cast_sum,
    Nat.cast_pow,Finset.sum_div]
  exact Finset.sum_le_sum (fun _ hj => w.Wterm hj)

end Mediation.Planes.ScalarTest.Data
