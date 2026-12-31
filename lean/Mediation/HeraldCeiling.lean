import Mediation.HeraldPath
import Mediation.HeraldIntegral

/-! Appendix D, pathwise sharp upper bounds. Both barriers are proved
from the equations for s and e₂. Clipping only extends the second
functional to s<s₃, where it cannot exceed its threshold. -/

noncomputable section
namespace Mediation.Herald
open Real Set Mediation.Limits Filter Topology
set_option maxHeartbeats 2600000

def barrier (s e : ℝ) :=
  artanh s + accumulate (min (spread s e) (1/4))

theorem spread_nonneg {s e x y z : ℝ} (hs : s < 1)
    (sum : x+y+z=1-s) (he : e = pair x y z) : 0 ≤ spread s e := by
  rw [spread,sub_nonneg,div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr hs)),← sum,he,pair]
  linarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]

theorem spread_lt {s e : ℝ} (hs : s < 1) (h : critical*s^2 ≤ e) (high : s3 < s) :
    spread s e < 1/4 := by
  by_contra! h'
  rw [spread,le_sub_comm,div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr hs))] at h'
  exact high.not_ge (rank_three_ceiling hs.le h (by linarith only [h']))

theorem barrier_low {s e : ℝ} (hs : 0 ≤ s) (h : s ≤ s3) : barrier s e ≤ artanh s4 := by
  have b := accumulate_mono (min_le_right (spread s e) (1/4))
  rw [accumulate_quarter] at b
  rw [barrier,s4,artanh_tanh]
  exact add_le_add (artanh_le_artanh (by linarith) (by linarith only [rank_three]) h) b

theorem barrier_cont {s e : ℝ → ℝ} {S : Set ℝ} (cs : ContinuousOn s S)
    (ce : ContinuousOn e S) (live : ∀ t ∈ S, s t ∈ Ioo (-1:ℝ) 1) :
    ContinuousOn (fun t => barrier (s t) (e t)) S := by
  have c1 : ContinuousOn (fun t => spread (s t) (e t)) S :=
    continuousOn_const.sub ((continuousOn_const.mul ce).div ((continuousOn_const.sub cs).pow 2)
      (fun t ht => (sq_pos_of_pos (sub_pos.mpr (live t ht).2)).ne'))
  have c2 : ContinuousOn (fun t => artanh (s t)) S :=
    fun t ht => (artanh_deriv (live t ht)).continuousAt.comp_continuousWithinAt (cs t ht)
  exact c2.add (accumulate_cont.comp_continuousOn (c1.inf continuousOn_const))

theorem spread_deriv {s e : ℝ → ℝ} {v u w : ℝ}
    (ds : HasDerivWithinAt s u (Ici v) v) (de : HasDerivWithinAt e w (Ici v) v)
    (hs : s v < 1) :
    HasDerivWithinAt (fun t => spread (s t) (e t))
      (velocity (s v) (e v) u w) (Ici v) v := by
  have p := sub_pos.mpr hs
  have d := (((de.const_mul 3).div ((ds.const_sub 1).pow 2) (sq_pos_of_pos p).ne').const_sub 1)
  convert d using 1
  · rfl
  simp only [velocity,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

theorem barrier_deriv {s e : ℝ → ℝ} {v u w : ℝ}
    (ds : HasDerivWithinAt s u (Ici v) v) (de : HasDerivWithinAt e w (Ici v) v)
    (hs : s v ∈ Ioo (-1:ℝ) 1)
    (hi : spread (s v) (e v) < 1/4) :
    HasDerivWithinAt (fun t => barrier (s t) (e t))
      (slopeGain (s v) (e v) (√(spread (s v) (e v))) u w) (Ici v) v := by
  have d := spread_deriv ds de hs.2
  have h : HasDerivWithinAt (fun t => min (spread (s t) (e t)) (1/4))
      (velocity (s v) (e v) u w) (Ici v) v := by
    apply d.congr_of_eventuallyEq_of_mem _ (self_mem_Ici)
    filter_upwards [d.continuousWithinAt (Iio_mem_nhds hi)] with t ht using min_eq_left (le_of_lt ht)
  have f := (artanh_deriv hs).comp_hasDerivWithinAt v ds
  have g := (accumulate_deriv _).comp_hasDerivWithinAt v h
  convert f.add g using 1
  · rfl
  simp only [integrand,min_eq_left hi.le,min_eq_left
    (sqrt_le_iff.mpr (show 0 ≤ (1:ℝ)/2 ∧ spread (s v) (e v) ≤ (1/2)^2 by
      exact ⟨by norm_num,by linarith only [hi]⟩)),slopeGain]
  ring

theorem second_barrier {a b : ℝ} (r : Path a b)
    (init : critical * (r.s a)^2 ≤ r.e a) (start : barrier (r.s a) (r.e a) ≤ artanh s4) :
    ∀ v ∈ Icc a b, barrier (r.s v) (r.e v) ≤ artanh s4 := by
  let F (v : ℝ) := barrier (r.s v) (r.e v) - artanh s4
  have live (v) (hv : v ∈ Icc a b) : r.s v ∈ Ioo (-1:ℝ) 1 :=
    ⟨by linarith only [(r.live v hv).1],(r.live v hv).2.1⟩
  have cF : ContinuousOn F (Icc a b) :=
    (barrier_cont r.cs r.ce live).sub continuousOn_const
  have contact (v : ℝ) (hv : v ∈ Ico a b) (h : 0 < F v) (_h : F v < 1) :
      ∃ D ≤ (0:ℝ), HasDerivWithinAt F D (Ici v) v := by
    have hc := Ico_subset_Icc_self hv
    obtain ⟨sp,su,_⟩ := r.live v hc
    have excess : artanh s4 < barrier (r.s v) (r.e v) := sub_pos.mp h
    have gt : s3 < r.s v := lt_of_not_ge (fun u => excess.not_ge (barrier_low sp u))
    obtain ⟨x,y,z,f,hz,zy,yx,sum,he,ds,de⟩ := r.frozen v hv
      (by linarith only [gt,rank_three])
    have lo := spread_nonneg su sum he
    have hi := spread_lt su (first_barrier r init v hc) gt
    let t := √(spread (r.s v) (r.e v))
    have ht : t ∈ Icc (0:ℝ) (1/2) :=
      ⟨sqrt_nonneg _,sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hi]⟩⟩
    have eq : t^2 = spread (r.s v) (r.e v) := sq_sqrt lo
    obtain ⟨hl,hu⟩ := gain_level (live v hc) ht (by
      rw [barrier,min_eq_left hi.le] at excess
      rw [eq]
      exact excess.le)
    exact ⟨_,second_slope sp su hz zy yx sum he ht eq hl hu f,
      (barrier_deriv ds de (live v hc) hi).sub_const _⟩
  exact fun v hv => sub_nonpos.mp (fence r.ordered zero_lt_one cF (sub_nonpos.mpr start)
    contact v hv)

theorem barrier_ceiling {s e : ℝ} (hs : s ∈ Ioo (-1:ℝ) 1)
    (lo : 0 ≤ spread s e) (h : barrier s e ≤ artanh s4) : s ≤ s4 := by
  have p := accumulate_mono (le_min lo (by norm_num : (0:ℝ) ≤ 1/4))
  rw [accumulate_zero] at p
  apply (artanh_le_artanh_iff hs ⟨neg_one_lt_tanh _,tanh_lt_one _⟩).mp
  exact (le_add_of_nonneg_right p).trans h

/-- Finite histories may restart at s=0 after loss of entanglement.
An invertible filtering or a change of Bell labels that leaves s,e₂
unchanged requires no separate constructor. -/
inductive History : ℝ → ℝ → Prop where
  | start {e} (he : 0 ≤ e) : History 0 e
  | evolve {a b} (r : Path a b) (before : History (r.s a) (r.e a)) :
      History (r.s b) (r.e b)

theorem history_upper {s e : ℝ} (h : History s e) :
    critical*s^2 ≤ e ∧ barrier s e ≤ artanh s4 ∧ 0 ≤ s ∧ s ≤ s4 := by
  induction h with
  | start he =>
    exact ⟨by simpa using he,barrier_low le_rfl (by linarith only [rank_three]),
      le_rfl,by linarith only [rank_four]⟩
  | evolve r _ ih =>
    have hb := right_mem_Icc.mpr r.ordered
    have first := first_barrier r ih.1 _ hb
    have second := second_barrier r ih.1 ih.2.1 _ hb
    obtain ⟨sp,su,_⟩ := r.live _ hb
    obtain ⟨_,_,_,_,_,_,sum,he⟩ := r.masses _ hb
    exact ⟨first,second,sp,barrier_ceiling ⟨by linarith only [sp],su⟩
      (spread_nonneg su sum he) second⟩

theorem history_singular {s e : ℝ} (h : History s e) (hr : 4*e ≤ (1-s)^2) : s ≤ s3 :=
  rank_three_ceiling (by linarith only [(history_upper h).2.2.2,rank_four]) (history_upper h).1 hr

end Mediation.Herald
