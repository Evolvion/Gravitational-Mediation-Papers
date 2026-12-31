import Mediation.HeraldMedian
import Mathlib.Analysis.Calculus.MeanValue

/-! Appendix D. Continuous comparison only needs a derivative at a
positive contact inside a thin strip. The two invariants use symmetric
coordinates s and e₂, avoiding differentiation of ordered weights. -/

noncomputable section
namespace Mediation.Herald
open Mediation.Limits Set Filter Topology
set_option maxHeartbeats 2600000

theorem fence {F : ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b) (he : 0 < ε)
    (hc : ContinuousOn F (Icc a b)) (hi : F a ≤ 0)
    (h : ∀ t ∈ Ico a b, 0 < F t → F t < ε →
      ∃ D ≤ (0:ℝ), HasDerivWithinAt F D (Ici t) t) :
    ∀ x ∈ Icc a b, F x ≤ 0 := by
  intro x hx
  by_contra! hpos
  let δ := min (F x) ε / (2*(b-a+1))
  have p : 0 < 2*(b-a+1) := by linarith
  have d : 0 < δ := div_pos (lt_min hpos he) p
  have up : δ*(b-a+1) < min (F x) ε := by
    have e : δ*(b-a+1) = min (F x) ε / 2 := by
      unfold δ
      have l : 0 < b-a+1 := by linarith
      field_simp
    rw [e]
    linarith only [lt_min hpos he]
  let g (t : ℝ) := F t - δ*(t-a+1)
  have cg : ContinuousOn g (Icc a b) := hc.sub (by fun_prop)
  have closed : IsClosed ({t | g t ≤ 0} ∩ Icc a b) := by
    rw [inter_comm]
    exact cg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have start : a ∈ {t | g t ≤ 0} := by
    change F a - δ*(a-a+1) ≤ 0
    linarith
  have go : Icc a b ⊆ {t | g t ≤ 0} := by
    apply closed.Icc_subset_of_forall_exists_gt start
    rintro t ⟨ht : g t ≤ 0, ht'⟩ y hy
    rcases ht.lt_or_eq with hh|hh
    · have e : ∀ᶠ z in 𝓝[>] t, g z < 0 :=
        nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem ht')
          (cg t (Ico_subset_Icc_self ht') (Iio_mem_nhds hh))
      exact nonempty_of_mem (inter_mem (e.mono fun _ hz => hz.le) (Ioc_mem_nhdsGT hy))
    have low : 0 < F t := by
      unfold g at hh
      linarith only [hh, mul_pos d (show 0 < t-a+1 by linarith only [ht'.1])]
    have high : F t < ε := by
      unfold g at hh
      linarith only [hh,up,min_le_right (F x) ε,mul_lt_mul_of_pos_left ht'.2 d]
    obtain ⟨D,hd,der⟩ := h t ht' low high
    have dg : HasDerivWithinAt g (D-δ*1) (Ici t) t :=
      der.sub ((((hasDerivWithinAt_id t (Ici t)).sub_const a).add_const 1).const_mul δ)
    obtain ⟨z,hz,hzy⟩ : ∃ z, slope g t z < 0 ∧ z ∈ Ioc t y :=
      ((dg.liminf_right_slope_le (by linarith : D-δ*1 < 0)).and_eventually
        (Ioc_mem_nhdsGT hy)).exists
    rw [slope_def_field,hh,sub_zero,div_neg_iff] at hz
    refine ⟨z, ?_, hzy⟩
    change g z ≤ 0
    rcases hz with hz|hz <;> linarith only [hz,hzy.1]
  have q : g x ≤ 0 := go hx
  unfold g at q
  linarith only [up,q,min_le_left (F x) ε,mul_le_mul_of_nonneg_left hx.2 d.le]

/-- At each positive s the input data are a Bell triple and the
normalized Pauli equations for the two symmetric coordinates. -/
structure Path (a b : ℝ) where
  s : ℝ → ℝ
  e : ℝ → ℝ
  ordered : a ≤ b
  cs : ContinuousOn s (Icc a b)
  ce : ContinuousOn e (Icc a b)
  live : ∀ t ∈ Icc a b, 0 ≤ s t ∧ s t < 1 ∧ 0 < (s t)^2 + e t
  masses : ∀ t ∈ Icc a b, ∃ x y z, 0 ≤ z ∧ z ≤ y ∧ y ≤ x ∧
    x+y+z=1-s t ∧ e t = pair x y z
  frozen : ∀ t ∈ Ico a b, 0 < s t → ∃ (x y z : ℝ) (f : Frame), 0 ≤ z ∧ z ≤ y ∧ y ≤ x ∧
    x+y+z=1-s t ∧ e t = pair x y z ∧
    HasDerivWithinAt s (speed (diagonal (spin (s t) x y z) f)) (Ici t) t ∧
    HasDerivWithinAt e (moment x y z (diagonal (spin (s t) x y z) f)) (Ici t) t

/-- Bounded substitute for α* - e₂/s² at s=0. -/
def defect (s e : ℝ) := (critical*s^2-e)/(s^2+e)

theorem first_barrier {a b : ℝ} (r : Path a b) (init : critical * (r.s a)^2 ≤ r.e a) :
    ∀ t ∈ Icc a b, critical * (r.s t)^2 ≤ r.e t := by
  let F (t : ℝ) := defect (r.s t) (r.e t)
  have cp := critical_bounds.1
  let ε := (critical-4/3)/3
  have ep : 0 < ε := by unfold ε; linarith
  have cF : ContinuousOn F (Icc a b) :=
    ((continuousOn_const.mul (r.cs.pow 2)).sub r.ce).div ((r.cs.pow 2).add r.ce)
      (fun t ht => (r.live t ht).2.2.ne')
  have fi : F a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr init)
    (r.live a (left_mem_Icc.mpr r.ordered)).2.2.le
  have contact (t : ℝ) (ht : t ∈ Ico a b) (low : 0 < F t) (high : F t < ε) :
      ∃ D ≤ (0:ℝ), HasDerivWithinAt F D (Ici t) t := by
    obtain ⟨sp,_,dp⟩ := r.live t (Ico_subset_Icc_self ht)
    unfold F defect at low high
    rw [lt_div_iff₀ dp] at low
    rw [div_lt_iff₀ dp] at high
    have st : 0 < r.s t := sp.lt_of_ne (by
      intro h
      rw [← h] at dp low
      linarith only [dp,low])
    obtain ⟨x,y,z,f,hz,hzy,hyx,sum,eq,ds,de⟩ := r.frozen t ht st
    let α := r.e t / (r.s t)^2
    have lo : 4/3 ≤ α := by
      unfold α
      rw [le_div_iff₀ (by positivity)]
      by_contra! h
      unfold ε at high
      linarith only [high,h,mul_pos (sub_pos.mpr cp)
        (show 0 < 2*(r.s t)^2-r.e t by linarith only [h,sq_pos_of_pos st])]
    have hi : α ≤ critical := (div_le_iff₀ (by positivity)).mpr (by linarith only [low])
    have eα : r.e t = α * (r.s t)^2 := (div_mul_cancel₀ _ (sq_pos_of_pos st).ne').symm
    have sl := first_slope st lo hi hz hzy hyx sum (eq.symm.trans eα) f
    have D := (((ds.pow 2).const_mul critical).sub de).div ((ds.pow 2).add de) dp.ne'
    refine ⟨_, ?_, D⟩
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    simp only [Pi.pow_apply, Pi.add_apply, Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [eα]
    linarith only [mul_nonneg (show 0 ≤ (1+critical)*(r.s t)^2 from
      mul_nonneg (by linarith only [cp]) (sq_nonneg _)) sl]
  intro t ht
  have p := fence r.ordered ep cF fi contact t ht
  unfold F defect at p
  rw [div_le_iff₀ (r.live t ht).2.2] at p
  linarith only [p]

theorem rank_three_ceiling {s e : ℝ} (h1 : s ≤ 1)
    (h : critical * s^2 ≤ e) (hr : 4*e ≤ (1-s)^2) : s ≤ s3 := by
  have b : 2*ratio*s ≤ 1-s := by
    apply le_of_sq_le_sq _ (by linarith)
    unfold critical at h
    linarith only [h,hr]
  have p : 0 < s3 := by linarith only [rank_three]
  unfold ratio at b
  field_simp at b
  linarith

end Mediation.Herald
