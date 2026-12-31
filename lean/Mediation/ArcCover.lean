import Mediation.ArcPolynomial
import Mediation.ArcPole
import Mediation.ArcReflection

/-! Two polynomial checks cover all directions. The first interval
is closed on the left and the shared endpoint belongs to the second. -/

noncomputable section
namespace Mediation.ArcPoly
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

variable {g f : Mesh} {T : Finset ℕ} {X Y : Pattern} {c : Tilt}

structure Joint (g f : Mesh) : Prop where
  low : Valid g
  high : Valid f
  first : g.left = 0
  join : g.right = f.left
  last : f.right = 5
  cut : g.p = f.p
  branch : g.mixed = f.mixed
  same : distance g = distance f
  start : accepted g = true
  finish : accepted f = true

theorem interval_score (h : Valid g) (ha : accepted g = true)
    (hx : admissible g.p T X) (hy : admissible g.p T Y)
    (hz : orthogonal T X (axisOf c)) (hs : g.mixed = false → X = Y)
    (hl : (g.left:ℝ) ≤ 5*c.val) (hr : 5*c.val < g.right) :
    interaction (distance g) T X Y ≤ lambda := by
  obtain ⟨y,hp,he⟩ := covers hl hr
  have hd : direction h hp = c := Subtype.ext he
  exact certificate_bound h ha hp hx hy (hd.symm ▸ hz) hs

theorem nonnegative_score (h : Joint g f) (hx : admissible g.p T X)
    (hy : admissible g.p T Y) (hz : orthogonal T X (axisOf c))
    (hs : g.mixed = false → X = Y) (hc : 0 ≤ c.val) :
    interaction (distance g) T X Y ≤ lambda := by
  by_cases hp : c.val = 1
  · have he : c = pole := Subtype.ext hp
    exact pole_score h.low hx hy (he ▸ hz)
  have hc' : c.val < 1 := lt_of_le_of_ne (le_trans (le_abs_self _) c.property) hp
  rcases lt_or_ge (5*c.val) (g.right:ℝ) with hr | hl
  · exact interval_score h.low h.start hx hy hz hs (by rw [h.first,Nat.cast_zero];positivity) hr
  rw [h.same]
  rw [h.cut] at hx hy
  rw [h.branch] at hs
  rw [h.join] at hl
  exact interval_score h.high h.finish hx hy hz hs hl (by rw [h.last];norm_num;linarith)

theorem signed_score (h : Joint g f) (hx : fits axes g.p true T X)
    (hy : admissible g.p T Y) (hs : g.mixed = false → X = Y) :
    interaction (distance g) T X Y ≤ lambda := by
  obtain ⟨_,⟨c,rfl⟩,hz⟩ := hx.2 rfl
  rcases le_total 0 c.val with hc | hc
  · exact nonnegative_score h hx.1 hy hz hs hc
  rw [← mirrored_score]
  exact nonnegative_score h (mirrored_adm hx.1) (mirrored_adm hy) (mirrored_orth hz)
    (fun h => congrArg mirrored (hs h)) (neg_nonneg.mpr hc)

theorem full_bound (h : Joint g f) :
    correlation axes g.p true (!g.mixed) (distance g) ≤ lambda := by
  cases hm : g.mixed with
  | false =>
    apply (same_direction (dist_gt h.low)).mpr
    exact fun _ _ hx => signed_score h hx hx.1 (fun _ => rfl)
  | true =>
    apply upper_scores
    intro T X Y hx hy
    have hn : admissible g.p T (-Y) := by
      exact ⟨fun i hi hl => by simp [hy.1.1 i hi hl],
        fun i hi n hn => by simp [hy.1.2.1 i hi n hn],
        by simpa [amplitude] using hy.1.2.2⟩
    have hh := signed_score h hx hn (by simp [hm])
    have he : interaction (distance g) T X (-Y) = -interaction (distance g) T X Y := by
      simp [interaction,Finset.sum_neg_distrib]
    rw [he] at hh
    exact abs_le.mpr ⟨neg_le.mp hh,signed_score h hx hy.1 (by simp [hm])⟩

theorem upper_endpoint (h : Joint g f) {s : ℝ} (hs : distance g < s) :
    correlation axes g.p true (!g.mixed) s < Mediation.Distance.level := by
  have hp : 0 < g.p := by have := h.low.cut;omega
  exact (tilt_decreases axes hp true (!g.mixed) (dist_gt h.low)
    ((dist_gt h.low).trans hs) hs).trans ((full_bound h).trans_lt lambda_lt)

end Mediation.ArcPoly
