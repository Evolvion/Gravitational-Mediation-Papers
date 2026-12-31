import Mediation.ScalarQuot

/-! Exact real interpretation of the signed integer population and
the normalized grid weights. No convergence assumption on choose enters
the normalization or bound. -/

noncomputable section
namespace Mediation.Planes.ScalarTest.Data
open Mediation.Cell (indices pop splineError)
set_option maxHeartbeats 2600000

def F (d : Data) (j : ℤ) := (d.f j:ℝ)/d.Q
def g (d : Data) (j : ℤ) := (d.t j:ℝ)/d.scale
def q (d : Data) := (d.p:ℝ)/d.r

structure Valid (d : Data) : Prop where
  scale : d.Q = 10^24
  step : 0 < d.n
  count : 0 < d.m
  p : 0 < d.p
  r : 0 < d.r
  off : ∀ j ∉ indices d.m, d.f j = 0
  pos : ∀ j ∈ grid d.n d.m, 0 < d.t j

variable {d : Data} {j : ℤ}

theorem Valid.Qpos (w : d.Valid) : 0 < d.Q := by rw [w.scale]; norm_num

theorem Valid.sum_pos (w : d.Valid) : 0 < d.sumSq := by
  have := w.p
  unfold sumSq
  positivity

theorem Valid.scale_pos (w : d.Valid) : 0 < d.scale := by
  apply Finset.sum_pos w.pos
  exact ⟨0,by rw [grid,Finset.mem_Ico]; have := w.step; have := w.count; omega⟩

theorem Valid.g_pos (w : d.Valid) (hj : j ∈ grid d.n d.m) : 0 < d.g j :=
  div_pos (by exact_mod_cast w.pos _ hj) (by exact_mod_cast w.scale_pos)

theorem Valid.g_total (w : d.Valid) : ∑ j ∈ grid d.n d.m, d.g j = 1 := by
  unfold g
  rw [← Finset.sum_div,← Nat.cast_sum]
  exact div_self (by exact_mod_cast w.scale_pos.ne')

theorem Valid.f_off (w : d.Valid) (j) (hj : j ∉ indices d.m) : d.F j = 0 := by
  rw [F,w.off _ hj,Nat.cast_zero,zero_div]

theorem Valid.edge_pos (w : d.Valid) (hj : j ∈ indices d.m) :
    0 < d.t j + d.t (j+d.n) :=
  add_pos (w.pos _ (left_sub w.step d.m hj)) (w.pos _ (right_mem w.step hj))

theorem Valid.pop_eq (w : d.Valid) : pop d.q = (d.p:ℝ)^2/d.sumSq := by
  have hp := w.p
  have hr := w.r
  unfold pop q sumSq
  push_cast
  field_simp
  ring

theorem Valid.right_eq (w : d.Valid) : 1-pop d.q = (d.r:ℝ)^2/d.sumSq := by
  rw [w.pop_eq]
  have hp := w.p
  unfold sumSq
  push_cast
  field_simp
  ring

theorem Valid.signed (w : d.Valid) (j : ℤ) :
    z d.n d.F d.q j = (d.zInt j:ℝ)/(d.Q*d.sumSq:ℕ) := by
  rw [z,w.right_eq,w.pop_eq,zInt,F,F]
  push_cast
  ring

theorem share (d : Data) (j : ℤ) :
    edge d.n d.F d.g j =
      ((d.scale:ℝ)*d.f j)/((d.Q:ℝ)*(d.t j+(d.t (j+d.n):ℝ))) := by
  rw [edge,g,g,F,← add_div,div_div_eq_mul_div]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem scalar_W_pos (d : Data) : 0 ≤ W d.n d.m d.F d.g := by
  unfold W
  apply Finset.sum_nonneg
  intro j _
  rw [share,F]
  positivity

end Mediation.Planes.ScalarTest.Data
