import Mediation.RidgeFold

/-! A strict limiting lower bound implies a strict win for a finite
member of the sequence, with the tails included in the score. -/

noncomputable section
namespace Mediation.Ridge
open MeasureTheory Set Real Filter
open scoped Topology
set_option maxHeartbeats 3200000

def Matches (f : ℕ → ℝ → ℝ) :=
  ∀ i : ℕ, i < 2048 → ∀ x ∈ Ioo (node i) (node (i+1)),
    Tendsto (fun n => f n (x-1)) atTop (𝓝 (left (P i) (Q i))) ∧
    Tendsto (fun n => f n x) atTop (𝓝 (mid (P i) (Q i))) ∧
    Tendsto (fun n => f n (x+1)) atTop (𝓝 (right (P i) (Q i)))

def weighted (f : ℝ → ℝ) (x : ℝ) := g x * f x

theorem folded_limit {f : ℕ → ℝ → ℝ} (hc : ∀ n, Continuous (f n))
    (hb : ∀ n x, |f n x| ≤ 12) (hm : Matches f) {i : ℕ} (hi : i < 2048) :
    Tendsto (fun n => ∫ x in node i..node (i+1), fold (weighted (f n)) x)
      atTop (𝓝 (segment i)) := by
  rw [← integral_aim hi]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 36)
  · apply Eventually.of_forall
    intro n
    have hh : Continuous (fold (weighted (f n))) := by unfold fold weighted g; fun_prop
    exact hh.aestronglyMeasurable
  · apply Eventually.of_forall
    intro n
    apply Eventually.of_forall
    intro x _
    have hl (t : ℝ) : |weighted (f n) t| ≤ 12 := by
      rw [weighted,abs_mul,abs_of_pos (g_pos _)]
      exact (mul_le_mul (g_unit t) (hb n t) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [Real.norm_eq_abs,fold]
    exact (abs_add_three _ _ _).trans (by linarith only [hl (x-1),hl x,hl (x+1)])
  · exact continuous_const.intervalIntegrable _ _
  · rw [uIoc_of_le (node_lt _).le]
    filter_upwards [Ioo_ae_eq_Ioc (μ:=volume) (a:=node i) (b:=node (i+1))] with x hx h
    have hx' : x ∈ Ioo (node i) (node (i+1)) := Eq.mpr hx h
    obtain ⟨hl,hm,hr⟩ := hm i hi x hx'
    exact ((hl.const_mul (g (x-1))).add (hm.const_mul (g x))).add (hr.const_mul (g (x+1)))

theorem half_limit {f : ℕ → ℝ → ℝ} (hc : ∀ n, Continuous (f n))
    (hb : ∀ n x, |f n x| ≤ 12) (hm : Matches f) :
    Tendsto (fun n => ∫ x in (0:ℝ)..1/2, fold (weighted (f n)) x)
      atTop (𝓝 (∑ i ∈ Finset.range 2048, segment i)) := by
  have ht := tendsto_finsetSum
    (f:=fun i n => ∫ x in node i..node (i+1), fold (weighted (f n)) x)
    (a:=segment) (Finset.range 2048)
    (fun _ hi => folded_limit hc hb hm (Finset.mem_range.mp hi))
  apply ht.congr'
  apply Eventually.of_forall
  intro n
  have hh : Continuous (fold (weighted (f n))) := by unfold fold weighted g; fun_prop
  dsimp only
  rw [intervalIntegral.sum_integral_adjacent_intervals
    (a:=node) (fun _ _ => hh.intervalIntegrable _ _),
    show node 0=0 by norm_num [node],show node 2048=1/2 by norm_num [node,δ,step]]

theorem win_integral {f : ℕ → ℝ → ℝ} (hc : ∀ n, Continuous (f n))
    (hb : ∀ n x, |f n x| ≤ 12) (hm : Matches f) (hr : Matches (fun n => mirror (f n))) :
    ∃ n, 0 < ∫ t, g t * f n t := by
  have a := (half_limit hc hb hm).eventually_const_lt integrated_gain
  have b := (half_limit (f:=fun n => mirror (f n))
    (fun n => by unfold mirror; fun_prop) (fun n x => hb n (-x)) hr).eventually_const_lt integrated_gain
  obtain ⟨n,ha,hb'⟩ := (a.and b).exists
  have eq : weighted (mirror (f n)) = mirror (weighted (f n)) := by
    funext x
    simp only [weighted,mirror,g_even]
  rw [eq] at hb'
  have hh := halves (r:=weighted (f n)) (g_cont.mul (hc n))
  refine ⟨n,lt_of_lt_of_le ?_ (truncate (hc n) (hb n))⟩
  change 0 < (∫ t in (-(3/2):ℝ)..3/2, weighted (f n) t) - 24/10^11
  rw [← hh]
  linarith only [ha,hb']

end Mediation.Ridge
