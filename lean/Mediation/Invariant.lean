import Mediation.MovingFrame
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Paper II, continuous comparison and composition for normalized histories.
The differential equation and the normal form are explicit hypotheses.
Only a uniform upper bound for the coefficient is needed. -/

noncomputable section
namespace Mediation.Spin
open Set
set_option maxHeartbeats 1400000

/-- A one-sided comparison at positive contacts. No regularity of the
coefficient is needed, and the derivative can be right-sided. -/
theorem cannot_cross {F D : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (Icc a b))
    (hd : ∀ s ∈ Ico a b, HasDerivWithinAt F (D s) (Ici s) s)
    (hi : F a ≤ 0) (bound : ∀ s ∈ Ico a b, 0 < F s → D s ≤ M * F s) :
    F b ≤ 0 := by
  by_contra! hp
  let B (s : ℝ) := F b / 2 * Real.exp ((M+1)*(s-b))
  have pos (s : ℝ) : 0 < B s := by unfold B; positivity
  have der (s : ℝ) : HasDerivAt B ((M+1)*B s) s := by
    have d := ((((hasDerivAt_id' s).sub_const b).const_mul (M+1)).exp).const_mul (F b/2)
    convert d using 1
    unfold B
    ring
  have strict : ∀ s ∈ Ico a b, F s = B s → D s < (M+1)*B s := by
    intro s hs he
    have hh := bound s hs (he.symm ▸ pos s)
    rw [he] at hh
    linarith only [hh,pos s]
  have h := image_le_of_deriv_right_lt_deriv_boundary hc hd
    (hi.trans (pos a).le) der strict (right_mem_Icc.mpr hab)
  simp [B] at h
  linarith

/-- Frame data for a continuous segment. We require the frozen derivative,
not the differential inequality, invariance, or CHSH conclusion. -/
structure Segment (a b : ℝ) where
  t : ℝ → Axis
  x : ℝ → Axis
  u : ℝ → Axis
  y : ℝ → Axis
  v : ℝ → Axis
  gA : ℝ → ℝ
  gB : ℝ → ℝ
  cross : ℝ → ℝ
  ω : ℝ → ℝ
  scale : ℝ → ℝ
  M : ℝ
  ordered : a ≤ b
  live : ∀ s ∈ Icc a b, 0 < scale s
  dephasing : ∀ s ∈ Ico a b, cross s ^ 2 ≤ gA s * gB s
  coupling : ∀ s ∈ Ico a b, 16 * ω s ^ 2 ≤ gA s * gB s
  orthoA : ∀ s ∈ Ico a b, ortho (x s) (u s)
  orthoB : ∀ s ∈ Ico a b, ortho (y s) (v s)
  bounded : ∀ s ∈ Ico a b, len (u s) + len (v s) ≤ M
  continuous : ContinuousOn (fun s => scale s ^ 2 * (len (t s) - 1) / 2) (Icc a b)
  frozen : ∀ s ∈ Ico a b,
    HasDerivWithinAt (fun z => scale z ^ 2 * (len (t z) - 1) / 2)
      (scale s ^ 2 * flux (t s) (x s) (u s) (y s) (v s)
        (cross s / Real.sqrt (gA s * gB s)) (4 * ω s / Real.sqrt (gA s * gB s))) (Ici s) s

theorem segment_invariant {a b : ℝ} (r : Segment a b) (hi : len (r.t a) ≤ 1) :
    len (r.t b) ≤ 1 := by
  have init : r.scale a ^ 2 * (len (r.t a)-1) / 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hi)) (by norm_num)
  have last := cannot_cross (M:=r.M) r.ordered r.continuous r.frozen init (by
    intro s hs hpos
    have hw : (4 * r.ω s)^2 ≤ r.gA s * r.gB s := by linarith only [r.coupling s hs]
    have h := flux_bound (r.t s) (r.orthoA s hs) (r.orthoB s hs)
      (scaled_rate (r.dephasing s hs)) (scaled_rate hw)
    have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg (r.scale s))
    have h2 := mul_le_mul_of_nonneg_right (r.bounded s hs) (le_of_lt hpos)
    linarith only [h1,h2])
  have p := sq_pos_of_pos (r.live b (right_mem_Icc.mpr r.ordered))
  by_contra! hg
  linarith only [last, mul_pos p (sub_pos.mpr hg)]

/-- A filter preserving normalized singular values, or a rotation changing
their signs and order, can be represented by an equal-length step.
A separable reset can start a new history at any point in the ball. -/
inductive Reach : Axis → Prop where
  | start {t} (h : len t ≤ 1) : Reach t
  | relabel {s t} (before : Reach s) (he : len t = len s) : Reach t
  | evolve {a b} (r : Segment a b) (before : Reach (r.t a)) : Reach (r.t b)

theorem history {t : Axis} (hr : Reach t) : len t ≤ 1 := by
  induction hr with
  | start h => exact h
  | relabel _ he ih => exact he.trans_le ih
  | evolve r _ ih => exact segment_invariant r ih

/-- Final product filters can be singular. The array T is the terminal
zero-mean tensor expressed in the local effect frames. -/
theorem history_chsh {t : Axis} (hr : Reach t) {T : Tensor} (ht : mass T = len t)
    {f h : ℝ} (hf : f^2 ≤ 1) (hh : h^2 ≤ 1) (live : 0 < 1+f*h*T 2 2)
    {a a' b b' : Axis} (ha : len a = 1) (ha' : len a' = 1)
    (hb : len b = 1) (hb' : len b' = 1) :
    |score (filtered T f h) a a' b b'| ≤ 2 :=
  filtered_chsh (ht.trans_le (history hr)) hf hh live ha ha' hb hb'

end Mediation.Spin
