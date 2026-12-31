import Mediation.HeraldAxial

/-! Compactness replaces both iterated ODE limits and the uniform
Euler remainder. Minimize t between two slightly tilted gain levels.
A strict interior improvement is possible at every positive t. -/

noncomputable section
namespace Mediation.Herald
open Real Mediation.Limits Filter Set Topology
set_option maxHeartbeats 3200000

def horizon := tanh (artanh s4+1)
def target (t : ℝ) := tanh (artanh s4-primitive t)

theorem horizon_range : s3 < horizon ∧ horizon < 1 := by
  have p : s4 < horizon := by
    apply (artanh_lt_artanh_iff (x:=s4) (y:=horizon) (by
      constructor <;> linarith only [rank_four])
      ⟨neg_one_lt_tanh _,tanh_lt_one _⟩).mp
    rw [horizon,artanh_tanh]
    linarith
  exact ⟨by linarith only [p,rank_three,rank_four],tanh_lt_one _⟩

theorem primitive_nonneg {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) : 0 ≤ primitive t := by
  rw [← recover ht,← accumulate_zero]
  exact accumulate_mono (sq_nonneg _)

theorem initial_tilt (a : ℝ) : tilt a (s3,1/2) = artanh s4-a/2 := by
  simp only [tilt,primitive_half,s4,artanh_tanh]
  ring

theorem near_curve {s t a : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) (ha : a ∈ Ioc (0:ℝ) 1)
    (lo : tilt a (s3,1/2) ≤ tilt a (s,t))
    (hi : tilt (-a) (s,t) ≤ tilt (-a) (s3,1/2)) :
    |artanh s - (artanh s4-primitive t)| ≤ a/2 ∧ artanh s < artanh horizon := by
  rw [initial_tilt] at lo hi
  simp only [tilt] at lo hi
  have p := mul_nonneg ha.1.le ht.1
  constructor
  · rw [abs_le]
    constructor <;> linarith only [lo,hi,p]
  · rw [horizon,artanh_tanh]
    linarith only [hi,p,ha.2,primitive_nonneg ht]

theorem tilt_cont {b : ℝ} (hb : 0 ≤ b) (a : ℝ) :
    ContinuousOn (tilt a) (Icc s3 horizon ×ˢ Icc b (1/2)) := by
  intro p hp
  have hs : p.1 ∈ Ioo (-1:ℝ) 1 :=
    ⟨by linarith only [hp.1.1,rank_three],hp.1.2.trans_lt horizon_range.2⟩
  have ht : p.2 ∈ Icc (0:ℝ) (1/2) := ⟨hb.trans hp.2.1,hp.2.2⟩
  have c1 : ContinuousAt (fun z : Plane => artanh z.1) p :=
    (artanh_deriv hs).continuousAt.comp continuousAt_fst
  have c2 : ContinuousAt (fun z : Plane => primitive z.2) p :=
    (primitive_deriv ht).continuousAt.comp continuousAt_snd
  exact ((c1.add c2).sub (continuousAt_snd.const_mul a)).continuousWithinAt

theorem reach_section {b a : ℝ} (hb : b ∈ Icc (0:ℝ) (1/2)) (ha : a ∈ Ioc (0:ℝ) 1) :
    ∃ s ∈ Icc s3 horizon, (s,b) ∈ closure seconds ∧
      |artanh s - (artanh s4-primitive b)| ≤ a/2 := by
  let box := Icc s3 horizon ×ˢ Icc b (1/2)
  let f (z : Plane) := (tilt a z,tilt (-a) z)
  let sides := Ici (tilt a (s3,1/2)) ×ˢ Iic (tilt (-a) (s3,1/2))
  let admissible := (box ∩ f ⁻¹' sides) ∩ closure seconds
  have compact : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have cf : ContinuousOn f box := (tilt_cont hb.1 a).prodMk (tilt_cont hb.1 (-a))
  have small : IsCompact admissible :=
    (compact.of_isClosed_subset (cf.preimage_isClosed_of_isClosed compact.isClosed
      (isClosed_Ici.prod isClosed_Iic)) inter_subset_left).inter_right isClosed_closure
  have initial : (s3,(1:ℝ)/2) ∈ admissible :=
    ⟨⟨⟨left_mem_Icc.mpr horizon_range.1.le,right_mem_Icc.mpr hb.2⟩,
      by simp [f,sides]⟩,second_start⟩
  obtain ⟨⟨s,t⟩,⟨⟨⟨hs,ht⟩,lo,hi⟩,reached⟩,minim⟩ := small.exists_isMinOn
    ⟨_,initial⟩ (continuous_snd.continuousOn : ContinuousOn Prod.snd admissible)
  change s ∈ Icc s3 horizon at hs
  change t ∈ Icc b (1/2) at ht
  have kt : t ∈ Icc (0:ℝ) (1/2) := ⟨hb.1.trans ht.1,ht.2⟩
  have g := near_curve (s:=s) kt ha lo hi
  rcases ht.1.eq_or_lt with rfl|u
  · exact ⟨s,hs,reached,g.1⟩
  have pos : 0 ≤ s := by linarith only [hs.1,rank_three]
  have lt : s < horizon := (artanh_lt_artanh_iff
    ⟨by linarith only [pos],hs.2.trans_lt horizon_range.2⟩
    ⟨neg_one_lt_tanh _,tanh_lt_one _⟩).mp g.2
  obtain ⟨p,hp,p1,p2,p3,p4,p5,p6⟩ := improve_axial reached pos lt horizon_range.2
    ⟨u,ht.2⟩ hb.1 ha.1
  have h : p ∈ admissible :=
    ⟨⟨⟨⟨hs.1.trans p1.le,p2.le⟩,p3.le,p4.le.trans ht.2⟩,le_trans lo p5.le,
      le_trans p6.le hi⟩,hp⟩
  exact False.elim (p4.not_ge (isMinOn_iff.mp minim p h))

/-- The entire ideal second-stage curve belongs to the closure of
finite pulses, including the terminal balanced Bell state. -/
theorem second_target {b : ℝ} (hb : b ∈ Icc (0:ℝ) (1/2)) :
    (target b,b) ∈ closure seconds := by
  rw [← closure_closure (s:=seconds)]
  apply Metric.mem_closure_iff.mpr
  intro ε he
  let r := artanh s4-primitive b
  have c : Continuous (fun x : ℝ => (tanh x,b)) := by
    have h : Continuous tanh := by
      rw [show tanh = (fun x : ℝ => (exp x-exp (-x))/(exp x+exp (-x))) from funext tanh_eq]
      exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)
    exact h.prodMk continuous_const
  obtain ⟨δ,p,d⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x:=r)) ε he
  obtain ⟨s,hs,h,g⟩ := reach_section hb (show min δ 1 ∈ Ioc (0:ℝ) 1 from
    ⟨lt_min p zero_lt_one,min_le_right _ _⟩)
  have k : dist (artanh s) r < δ := by
    rw [Real.dist_eq]
    unfold r
    linarith only [g,p,min_le_left δ 1]
  have e := d k
  have sp : s ∈ Ioo (-1:ℝ) 1 :=
    ⟨by linarith only [hs.1,rank_three],hs.2.trans_lt horizon_range.2⟩
  rw [tanh_artanh sp,dist_comm] at e
  exact ⟨(s,b),h,e⟩

theorem second_limit : (s4,(0:ℝ)) ∈ closure seconds := by
  have h := second_target (b:=0) (by norm_num)
  simpa [target,primitive,tanh_artanh (show s4 ∈ Ioo (-1:ℝ) 1 by
    constructor <;> linarith only [rank_four])] using h

end Mediation.Herald
