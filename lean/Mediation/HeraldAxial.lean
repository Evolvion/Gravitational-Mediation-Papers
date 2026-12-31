import Mediation.HeraldTilt
import Mediation.HeraldTriplet

/-! Second-stage finite histories. On the closure of these histories
one step can strictly decrease t, increase s, and improve both tilted
bounds simultaneously. Every step has finite control and positive trace. -/

noncomputable section
namespace Mediation.Herald
open Real Mediation.Spin Mediation.Limits Filter Set Topology
set_option maxHeartbeats 3200000

theorem flip (s : ℝ) : axial (s,1/2) = (-(triplet s).1,(triplet s).2) := by
  simp [axial,triplet]
  ring

inductive Second : Plane → Prop where
  | start {s} (first : First s) : Second (s,1/2)
  | advance {v p : Plane} {d : ℝ} {x u : Axis} (before : Second v)
      (ho : ortho x u) (hg : len u < len x) (hd : 0 < d)
      (live : 0 < traceAt x u (axial v) d) (srange : p.1 ∈ Ioo (0:ℝ) 1)
      (trange : p.2 ∈ Ioo (0:ℝ) (1/2)) (result : turn x u (axial v) d = axial p) :
      Second p

def seconds : Set Plane := {v | Second v}

theorem second_domain {v : Plane} (h : Second v) :
    0 ≤ v.1 ∧ v.1 < 1 ∧ v.2 ∈ Ioc (0:ℝ) (1/2) := by
  cases h with
  | start g => exact ⟨(first_domain g).1,(first_domain g).2,by norm_num⟩
  | advance _ _ _ _ _ s t _ => exact ⟨s.1.le,s.2,t.1,t.2.le⟩

theorem second_start : (s3,(1:ℝ)/2) ∈ closure seconds := by
  apply advance_closure (f:=fun s => (s,(1:ℝ)/2)) first_limit (by fun_prop)
  exact Eventually.of_forall (fun _ h => Second.start h)

theorem second_closure {v : Plane} {d : ℝ} {x u : Axis} (hs : v ∈ closure seconds)
    (ho : ortho x u) (hg : len u < len x) (hd : 0 < d)
    (live : 0 < traceAt x u (axial v) d) (srange : (nextTwo x u v d).1 ∈ Ioo (0:ℝ) 1)
    (trange : (nextTwo x u v d).2 ∈ Ioo (0:ℝ) (1/2)) :
    nextTwo x u v d ∈ closure seconds := by
  have tc : Continuous (fun z => traceAt x u (axial z) d) := (trace_cont x u d).comp axial_cont
  have c : ContinuousAt (fun z => nextTwo x u z d) v :=
    (decode_cont srange.2).comp (f:=fun z => turn x u (axial z) d)
      ((turn_cont live).comp axial_cont.continuousAt)
  apply advance_closure hs c
  filter_upwards [close_gt tc.continuousAt live,close_gt c.fst srange.1,close_lt c.fst srange.2,
    close_gt c.snd trange.1,close_lt c.snd trange.2] with z hz hp hq hk hl
  intro before
  exact Second.advance before ho hg hd hz ⟨hp,hq⟩ ⟨hk,hl⟩ (axial_decode hq).symm

theorem improve_axial {s t a b m : ℝ} (h : (s,t) ∈ closure seconds) (hs : 0 ≤ s)
    (hu : s < m) (hm : m < 1) (ht : t ∈ Ioc b (1/2)) (hb : 0 ≤ b) (ha : 0 < a) :
    ∃ p ∈ closure seconds, s < p.1 ∧ p.1 < m ∧ b < p.2 ∧ p.2 < t ∧
      tilt a (s,t) < tilt a p ∧ tilt (-a) p < tilt (-a) (s,t) := by
  have kt : t ∈ Ioc (0:ℝ) (1/2) := ⟨hb.trans_lt ht.1,ht.2⟩
  have ks : s ∈ Ioo (-1:ℝ) 1 := ⟨by linarith only [hs],hu.trans hm⟩
  obtain ⟨e,he,sp,tp,up,down⟩ := finite_tilt hs ks.2 kt ha
  obtain ⟨ho,hg⟩ := valid_vectors 1 (optimal_range kt).2 he
  let x := X 1 e
  let u := U 1 (optimal t) e
  let V := nextTwo x u (s,t)
  have z : V 0 = (s,t) := nextTwo_zero _ _ t ks.2
  obtain ⟨d1,d2⟩ := second_derivative t (optimal t) ks.2 he.1
  have a1 : ∀ᶠ d in 𝓝[>] (0:ℝ), (V 0).1 < (V d).1 := advance_pos d1 sp
  have a2 : ∀ᶠ d in 𝓝[>] (0:ℝ), (V d).2 < (V 0).2 := advance_neg d2 tp
  have a3 : ∀ᶠ d in 𝓝[>] (0:ℝ), tilt a (V 0) < tilt a (V d) :=
    advance_pos (tilt_deriv a ks (Ioc_subset_Icc_self kt) he.1) up
  have a4 : ∀ᶠ d in 𝓝[>] (0:ℝ), tilt (-a) (V d) < tilt (-a) (V 0) :=
    advance_neg (tilt_deriv (-a) ks (Ioc_subset_Icc_self kt) he.1) down
  rw [z] at a1 a2 a3 a4
  have c1 : ContinuousAt (fun d => (V d).1) 0 := d1.continuousAt
  have c2 : ContinuousAt (fun d => (V d).2) 0 := d2.continuousAt
  have b1 := (close_lt c1 (show (V 0).1 < m by rw [z]; exact hu)).filter_mono
    (nhdsWithin_le_nhds (s:=Ioi 0))
  have b2 := (close_gt c2 (show b < (V 0).2 by rw [z]; exact ht.1)).filter_mono
    (nhdsWithin_le_nhds (s:=Ioi 0))
  have k : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,live,p1,p2,p3,p4,q1,q2⟩ :=
    (k.and ((trace_live x u (axial (s,t))).and (a1.and
      (a2.and (a3.and (a4.and (b1.and b2))))))).exists
  have reached : V d ∈ closure seconds := second_closure h ho hg hd live
    ⟨hs.trans_lt p1,q1.trans hm⟩ ⟨hb.trans_lt q2,p2.trans_le ht.2⟩
  exact ⟨V d,reached,p1,q1,q2,p2,p3,p4⟩

end Mediation.Herald
