import Mediation.ScalarBoost
import Mediation.OffsetFourier

/-! The integer scalar vertex check implies the full continuous
two-axis corner condition. Its external data are the Gaussian sample
array, positive grid parameters and one visibility enclosure. -/

namespace Mediation.Planes.ScalarTest
open Mediation.Cell (indices pop splineError)
set_option maxHeartbeats 2600000

def vertex (Q : ℕ) (n m : ℤ) (p r : ℕ) (f : ℤ → ℕ) (V : ℕ)
    (h z y l k : ℚ) (steps fuel : ℕ) : Bool :=
  let d := prepare Q n m p r f (firstGuess p r V) steps
  decide (visibilityUpper Q V l k ≤ 1) &&
    d.verify (2*z) h (charge z y) (squaredUpper Q p r V l k) fuel

namespace Data
variable {d : Data} {low h I e : ℚ} {fuel : ℕ} {v : ℝ}

theorem Valid.uniform (w : d.Valid) (hω : 0 < low)
    (pass : d.verify low h I e fuel = true) : d.Uniform low h I e := by
  obtain ⟨⟨b,_,o,k⟩,s⟩ := verified pass
  exact Offset.scalar_sound w.scale w.step hω b w.O_rounded w.D_rounded o k s

theorem verify_checked (w : d.Valid) (hω : 0 < low)
    (live : 0 < coherenceSq d.q v) (up : coherenceSq d.q v ≤ (e:ℝ))
    (pass : d.verify low h I e fuel = true) :
    Cell.Checked low h d.n d.m d.F d.q v I := by
  obtain ⟨⟨b,a,_⟩,_⟩ := verified pass
  exact w.checked live up b a (w.uniform hω pass)

end Data

theorem vertex_checked {Q p r V steps fuel : ℕ} {n m : ℤ} {f : ℤ → ℕ}
    {h z y l k : ℚ} {u : ℝ} (hq : Q=10^24) (hn : 0 < n) (hm : 0 < m)
    (hp : 0 < p) (hr : 0 < r) (off : ∀ j ∉ indices m, f j = 0)
    (hz : 0 < z) (hl : 0 < l) (hk : 0 < k)
    (upper : Real.exp (-(2*u)*(h:ℝ)) ≤ (V:ℝ)/Q)
    (pass : vertex Q n m p r f V h z y l k steps fuel = true) :
    |Cell.boost l k * Real.exp (-u*(h:ℝ))| ≤ 1 ∧
    Cell.Checked (2*(z:ℝ)) h n m (fun j => (f j:ℝ)/Q) ((p:ℝ)/r)
      (Cell.boost l k * Real.exp (-u*(h:ℝ))) (Cell.interactionError z y) := by
  unfold vertex at pass
  dsimp only at pass
  rw [Bool.and_eq_true] at pass
  obtain ⟨a,b⟩ := pass
  have w := prepare_valid Q n m p r f (firstGuess p r V) steps hq hn hm hp hr off
  have c : Cell.Checked ((2*z:ℚ):ℝ) h n m (fun j => (f j:ℝ)/Q) ((p:ℝ)/r)
      (Cell.boost l k * Real.exp (-u*(h:ℝ))) ((charge z y:ℚ):ℝ) :=
    Data.verify_checked w (by positivity : 0 < 2*z)
      (w.coherence_pos (v:=Cell.boost l k * Real.exp (-u*(h:ℝ))) (by unfold Cell.boost; positivity))
      (w.squared_upper hl hk upper) b
  rw [charge_eq,Rat.cast_mul,Rat.cast_ofNat] at c
  exact ⟨visibility_le_one hl hk upper (of_decide_eq_true a),c⟩

end Mediation.Planes.ScalarTest
