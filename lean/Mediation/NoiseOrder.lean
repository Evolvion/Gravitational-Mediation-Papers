import Mediation.RawPaths

/-! Any violation for a larger pair of noise coordinates gives a
violation at the smaller pair, possibly with another separable input.
The two local binary measurements on each side are unchanged. -/

noncomputable section
namespace Mediation.Overlap
open Filter Set
open scoped Topology
set_option maxHeartbeats 3200000

def Wins (C D : ℝ) : Prop := ∃ r : Run, 2 < |score r C D|

theorem damp_add (u v s : ℝ) : damping (u+v) s = damping u s * damping v s := by
  unfold damping
  rw [← Complex.exp_add,Complex.ofReal_add]
  congr 1
  ring

theorem shared {C C' D : ℝ} (h : C ≤ C') (hw : Wins C' D) : Wins C D := by
  obtain ⟨r,hr⟩ := hw
  by_contra hn
  have he (z : ℝ) :
      |(∑ e, term r C D e * rot (dx r e + dy r e) z).re| ≤ 2 := by
    have hu : |score (phase r z z) C D| ≤ 2 := le_of_not_gt (fun h => hn ⟨_,h⟩)
    rw [local_phases] at hu
    have hh (s t : ℝ) : rot (s+t) z = rot s z * rot t z := by
      simp only [rot,Complex.ofReal_add,add_mul,Complex.exp_add]
    simpa only [hh,mul_assoc] using hu
  have hh (e : Entry r) : term r C D e * damping (C'-C) (dx r e + dy r e) =
      term r C' D e := by
    unfold term
    rw [show damping C' (dx r e + dy r e) =
      damping C (dx r e + dy r e) * damping (C'-C) (dx r e + dy r e) by
        rw [← damp_add,add_sub_cancel]]
    ring
  have hu := finite_average (term r C D) (fun e => dx r e + dy r e) (sub_nonneg.mpr h) he
  simp only [hh] at hu
  exact hr.not_ge hu

theorem local_noise {C D D' : ℝ} (h : D ≤ D') (hw : Wins C D') : Wins C D := by
  obtain ⟨r,hr⟩ := hw
  by_contra hn
  have he (z : ℝ) : |(∑ e, term r C D e * rot (dx r e) z).re| ≤ 2 := by
    have hu : |score (phase r z 0) C D| ≤ 2 := le_of_not_gt (fun h => hn ⟨_,h⟩)
    rw [local_phases] at hu
    simpa [rot] using hu
  have hh (e : Entry r) : term r C D e * damping (D'-D) (dx r e) = term r C D' e := by
    unfold term
    rw [show damping D' (dx r e) = damping D (dx r e) * damping (D'-D) (dx r e) by
      rw [← damp_add,add_sub_cancel]]
    ring
  have hu := finite_average (term r C D) (dx r) (sub_nonneg.mpr h) he
  simp only [hh] at hu
  exact hr.not_ge hu

theorem open_win {C D : ℝ} (hw : Wins C D) : ∃ D' > D, Wins C D' := by
  obtain ⟨r,hr⟩ := hw
  have h : ∀ᶠ t in 𝓝[>] D, 2 < |score r C t| :=
    ((continuous_score r C).abs.continuousAt.continuousWithinAt).eventually (lt_mem_nhds hr)
  obtain ⟨v,hv,hv'⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨v,hv',r,hv⟩

end Mediation.Overlap
