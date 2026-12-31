import Mediation.MomentRows

/-! Equivalence of the two infinite quadratic tests to the compressed
Pascal form. In particular every witness accepted by the series test
has a square-summable lift, including in the converse direction. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

open Mediation.Distance

def vanishes (p : ℕ) (x : Modes) : Prop := ∀ n < p, x n = 0

def deletes (extra : Bool) : ℕ := if extra then 2 else 1

def bounded (p : ℕ) (u : Disk) (b : ℝ) : Prop :=
  ∀ x : Modes, vanishes p x → ⟪block 0 u x, x⟫_ℝ ≤ b * ‖x‖^2

theorem constraints {u : Disk} (hu : 0 < u.val) (x : Modes) (extra : Bool) :
    vanishes (deletes extra) (transform 0 u x) ↔
      HasSum (fun i => vector u.val i * x (i+1)) (-x 0) ∧
      HasSum (fun i => (if extra then moment u.val else fun _ => 0) i * x (i+1)) 0 := by
  rw [← mass_iff]
  cases extra
  · simp [vanishes, deletes, hasSum_zero]
  · change vanishes 2 _ ↔ _
    constructor
    · intro h
      exact ⟨h 0 (by decide), (moment_iff hu x (h 0 (by decide))).mp (h 1 (by decide))⟩
    · rintro ⟨h,h'⟩ i hi
      interval_cases i
      · exact h
      · exact (moment_iff hu x h).mpr h'

theorem balance (u : Disk) (x : Modes) :
    HasSum (fun i => diagonal u.val i * x (i+1)^2)
      (level * ‖x‖^2 - ⟪block 0 u (transform 0 u x), transform 0 u x⟫_ℝ +
        (u.val-level) * x 0^2) := by
  have ha := form 0 u (transform 0 u x) (transform 0 u x)
  simp only [involutive, value, zero_add, pow_one, ← pow_mul] at ha
  have hb := (hasSum_nat_add_iff' 1).mpr (((squares x).mul_left level).sub ha)
  simp only [Finset.sum_range_one, mul_zero, pow_zero, mul_one] at hb
  convert hb using 1
  · funext i
    unfold diagonal
    ring
  · ring

theorem extend_tail {u : Disk} (h : 0 < u.val) (ht : u.val ≤ 0.86)
    {z : ℕ → ℝ} {E : ℝ} (he : HasSum (fun i => diagonal u.val i * z i^2) E)
    (C : ℝ) : ∃ x : Modes, x 0 = -C ∧ ∀ i, x (i+1) = z i := by
  let f : ℕ → ℝ := fun | 0 => -C | i+1 => z i
  have hs : Summable (fun i => f i ^ 2) := by
    apply (summable_nat_add_iff 1).mp
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (he.summable.mul_left 17)
    intro i
    have hh : 1/17 ≤ diagonal u.val i :=
      Mediation.Series.denom h.le ht (level_bounds.1.trans level_bounds.2.1) i
    change z i ^ 2 ≤ 17 * (diagonal u.val i * z i ^ 2)
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (z i))]
  exact ⟨⟨f,of_squares hs⟩, rfl, fun _ => rfl⟩

theorem safe_iff {u : Disk} (hu : 0 < u.val) (ht : u.val ≤ 0.86) (extra : Bool) :
    safe u.val extra ↔ bounded (deletes extra) u level := by
  constructor
  · intro h v hv
    let x := transform 0 u v
    have h' : transform 0 u x = v := involutive 0 u v
    obtain ⟨hm,hc⟩ := (constraints hu x extra).mp (by rwa [h'])
    have hi := h _ _ _ (balance u x) hm hc
    rw [h', neg_sq, show ‖x‖ = ‖v‖ from (transform 0 u).norm_map v] at hi
    linarith only [hi]
  · intro h z E C he hm hc
    obtain ⟨x,hx,hxs⟩ := extend_tail hu ht he C
    have hx' : vanishes (deletes extra) (transform 0 u x) := by
      rw [constraints hu x, hx, neg_neg]
      simp only [hxs]
      exact ⟨hm,hc⟩
    have hi := h _ hx'
    rw [LinearIsometry.norm_map] at hi
    have hb := balance u x
    simp only [hxs, hx, neg_sq] at hb
    linarith only [hb.unique he, hi]

end Mediation.Harmonic
