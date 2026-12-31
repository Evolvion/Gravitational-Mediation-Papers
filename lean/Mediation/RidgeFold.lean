import Mediation.RidgeTail

/-! Integer shifts and reflection reduce six momentum intervals to
one half-cell. A pointwise limit away from bin boundaries suffices.
All observables used before the limit may have finite dimension. -/

noncomputable section
namespace Mediation.Ridge
open MeasureTheory Set Real Filter
open scoped Topology
set_option maxHeartbeats 3200000

def node (i : ℕ) := (i:ℝ)*2*δ
def fold (r : ℝ → ℝ) (x : ℝ) := r (x-1) + r x + r (x+1)
def aim (i : ℕ) (x : ℝ) :=
  g (x-1)*left (P i) (Q i) + g x*mid (P i) (Q i) + g (x+1)*right (P i) (Q i)

theorem node_lt (i : ℕ) : node i < node (i+1) := by
  unfold node
  rw [Nat.cast_succ]
  linarith only [delta_pos]

theorem in_node {i : ℕ} (hi : i < 2048) {x : ℝ} (hx : x ∈ Ioo (node i) (node (i+1))) :
    x ∈ Ioo (0:ℝ) (1/2) := by
  have hh : ((i+1:ℕ):ℝ) ≤ 2048 := by exact_mod_cast hi
  refine ⟨lt_of_le_of_lt (by unfold node; have := delta_pos; positivity) hx.1,
    lt_of_lt_of_le hx.2 ?_⟩
  unfold node δ step
  linarith only [hh]

theorem integral_fold {r : ℝ → ℝ} (hr : Continuous r) :
    (∫ x in (0:ℝ)..1/2, fold r x) =
      (∫ x in (-(1:ℝ))..-(1/2), r x) + (∫ x in (0:ℝ)..1/2, r x) +
        (∫ x in (1:ℝ)..(3/2), r x) := by
  have h₁ : Continuous (fun x : ℝ => r (x-1)) := by fun_prop
  have h₂ : Continuous (fun x : ℝ => r (x+1)) := by fun_prop
  unfold fold
  rw [intervalIntegral.integral_add
      ((show Continuous (fun x => r (x-1)+r x) from h₁.add hr).intervalIntegrable _ _)
      (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (hr.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_right r,intervalIntegral.integral_comp_add_right r]
  norm_num

def mirror (r : ℝ → ℝ) (x : ℝ) := r (-x)

theorem halves {r : ℝ → ℝ} (hr : Continuous r) :
    (∫ x in (0:ℝ)..1/2, fold r x) + (∫ x in (0:ℝ)..1/2, fold (mirror r) x) =
      ∫ x in (-(3/2):ℝ)..3/2, r x := by
  rw [integral_fold hr,integral_fold (r:=mirror r) (by unfold mirror; fun_prop)]
  unfold mirror
  rw [intervalIntegral.integral_comp_neg r,intervalIntegral.integral_comp_neg r,
    intervalIntegral.integral_comp_neg r,neg_neg,neg_neg,neg_zero]
  have add (a b c : ℝ) := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hr.intervalIntegrable a b) (hr.intervalIntegrable b c)
  linarith only [add (-(3/2)) (-1) (-(1/2)),add (-(3/2)) (-(1/2)) 0,
    add (-(3/2)) 0 (1/2),add (-(3/2)) (1/2) 1,add (-(3/2)) 1 (3/2)]

theorem integral_aim {i : ℕ} (hi : i < 2048) :
    (∫ x in node i..node (i+1), aim i x) = segment i := by
  have h₁ : Continuous (fun x : ℝ => g (x-1)*left (P i) (Q i)) := by unfold g; fun_prop
  have h₂ : Continuous (fun x : ℝ => g x*mid (P i) (Q i)) := by unfold g; fun_prop
  have h₃ : Continuous (fun x : ℝ => g (x+1)*right (P i) (Q i)) := by unfold g; fun_prop
  have h₄ : Continuous (fun x : ℝ => g (x-1)*left (P i) (Q i) + g x*mid (P i) (Q i)) := h₁.add h₂
  have h₀ : (fun x : ℝ => g (x-1)) = fun x => g (1-x) := by
    funext x
    rw [← g_even (x-1),neg_sub]
  unfold aim segment bin
  rw [intervalIntegral.integral_add (h₄.intervalIntegrable _ _) (h₃.intervalIntegrable _ _),
    intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const,h₀,intervalIntegral.integral_comp_sub_left g,
    intervalIntegral.integral_comp_add_right g]
  rw [Nat.cast_sub (show 2*i+1 ≤ 2*step by unfold step; omega)]
  unfold node δ step
  push_cast
  ring_nf

end Mediation.Ridge
