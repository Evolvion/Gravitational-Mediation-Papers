import Mediation.ScalarEnvelope
import Mediation.OffsetSpectrum

/-! The integer scalar check produces the two coefficient enclosures
on the exact offset sample ranges, with certified positive denominator.
The adaptive frequency scan acts on these signed integer arrays. -/

noncomputable section
namespace Mediation.Planes.ScalarTest.Data
open Mediation.Cell (indices pop splineError)
set_option maxHeartbeats 2600000

theorem selected (Q : ℕ) (n m : ℤ) (p r : ℕ) (f : ℤ → ℕ) (A steps : ℕ)
    (hq : Q=10^24) (hn : 0 < n) (hm : 0 < m) (hp : 0 < p) (hr : 0 < r)
    (off : ∀ j ∉ indices m, f j = 0) :
    (Data.mk Q n m p r f (choose Q n m p r f A steps)).Valid :=
  ⟨hq,hn,hm,hp,hr,off,choose_pos _ _ _ _ _ _ _ _⟩

variable {d : Data} {low h I e : ℚ} {fuel : ℕ}

theorem Valid.O_rounded (w : d.Valid) :
    Offset.Rounded d.Q (-d.m+d.n) d.m (O d.n d.F d.g) (d.Oint d.scale) :=
  w.O_error

theorem Valid.D_rounded (w : d.Valid) :
    Offset.Rounded d.Q (-d.m) d.m (D d.n d.F d.g d.q) (d.Dint d.scale) :=
  w.D_error

theorem verified (pass : d.verify low h I e fuel = true) :
    (0 < d.den h I e ∧ 0 < d.limit h I e ∧
      d.Olist.length ≤ 16384 ∧ d.Dlist.length ≤ 16384) ∧
    Offset.scalar d.Q d.n d.Olist d.Dlist low (d.den h I e) (d.limit h I e) fuel = true := by
  simpa only [verify,Bool.and_eq_true,decide_eq_true_eq] using pass

theorem Valid.ratio_pos (w : d.Valid) : 0 < d.q :=
  div_pos (by exact_mod_cast w.p) (by exact_mod_cast w.r)

theorem Valid.coherence_pos (w : d.Valid) {v : ℝ} (hv : 0 < v) : 0 < coherenceSq d.q v := by
  have p := w.ratio_pos
  have q : 0 < pop d.q := by unfold pop; positivity
  have r := Cell.complement_pos d.q
  unfold coherenceSq
  positivity

theorem ratio_eq (d : Data) : (((d.p:ℚ)/d.r:ℚ):ℝ) = d.q := by
  unfold q
  push_cast
  rfl

end Mediation.Planes.ScalarTest.Data
