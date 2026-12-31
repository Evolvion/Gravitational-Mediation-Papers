import Mediation.MatchedLimit
import Mediation.Choices

/-! The constructive asymptotic laws of Paper III for any fixed choice
count. Equality of the leading terms is deduced from the measured
two-qubit signals. These are lower bounds on the full detector optimum. -/

noncomputable section
namespace Mediation.RingProbe
open scoped Topology
open Filter Mediation.Choices
set_option maxHeartbeats 2300000
variable {k l : ℕ} {ι : Type*} {L : Filter ι} {r p d x y : ι → ℝ}
  {w : ι → ℂ} {r₀ : ℝ}

theorem scale_ratio {c : ℝ} (hc : 0 < c) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i)
    (root : ∀ i, x i^(k+1) = ((k+1).factorial:ℝ) * d i)
    (ht : Tendsto (fun i => (y i - x i*(d i/c)) / x i^(k+2)) L
      (𝓝 (-1/(c*(k+2).factorial)))) :
    Tendsto (fun i => y i/(d i*x i)) L (𝓝 ((k+1:ℝ)/(c*(k+2)))) := by
  have hh := (ht.const_mul ((k+1).factorial:ℝ)).const_add (1/c)
  have he : 1/c + ((k+1).factorial:ℝ)*(-1/(c*(k+2).factorial)) = (k+1:ℝ)/(c*(k+2)) := by
    rw [Nat.factorial_succ (k+1)]
    push_cast
    field_simp
    ring
  rw [he] at hh
  apply hh.congr'
  filter_upwards with i
  have ha := hd i
  have hb := hx i
  rw [pow_succ (x i) (k+1),root]
  field_simp
  ring

/-- At x^((N−2))=(N−2)!d and m=o(x^(N−3)), the local reset protocol
attains (N−2)/(N−1) times dx. Here N=k+3. -/
theorem equal_rings (hw : ∀ i, ‖w i‖ ≤ p i) (hd : ∀ i, 0 < d i)
    (hx : ∀ i, 0 < x i) (ht : Tendsto x L (𝓝 0))
    (hm : Tendsto (fun i => (p i + d i) / x i^k) L (𝓝 0))
    (root : ∀ i, x i^(k+1) = ((k+1).factorial:ℝ) * d i) :
    Tendsto (fun i => measured k k (p i) (d i) 1 (w i) (x i) / (d i*x i)) L
      (𝓝 ((k+1:ℝ)/(k+2))) := by
  have hh := matched_limit (le_refl k) (tendsto_const_nhds (x:=(1:ℝ))) hw
      (fun i => (hd i).le) hx ht hm
  have h : Tendsto (fun i => (measured k k (p i) (d i) 1 (w i) (x i) -
      x i*(d i/1)) / x i^(k+2)) L (𝓝 (-1/(1*(k+2).factorial:ℝ))) := by
    convert hh using 2
    · ring
    · simp
      ring
  simpa only [one_mul] using scale_ratio (by norm_num : (0:ℝ)<1) hd hx root h

theorem effective_factor (a b : ℝ) : effective a b = a * (2+a/b) := by
  unfold effective
  ring

theorem effective_drift {a b : ℝ} (hb : 0 < b) :
    (b+a)*(1+a/b) - b*(1+(1+a/b)^2)/2 = effective a b / 2 := by
  unfold effective
  field_simp
  ring

/-- A strictly larger second ring avoids its leading reset penalty.
At amplitude ratio 1+d/p the effective slope is D/2. -/
theorem unequal_rings (hkl : k < l)
    (hw : ∀ i, ‖w i‖ ≤ p i) (hp : ∀ i, 0 < p i) (hd : ∀ i, 0 < d i)
    (hr : Tendsto (fun i => d i / p i) L (𝓝 r₀)) (hx : ∀ i, 0 < x i)
    (ht : Tendsto x L (𝓝 0)) (hm : Tendsto (fun i => (p i + d i) / x i^k) L (𝓝 0))
    (root : ∀ i, x i^(k+1) = ((k+1).factorial:ℝ) * effective (d i) (p i)) :
    Tendsto (fun i => measured k l (p i) (d i) (1+d i/p i) (w i) (x i) /
      (effective (d i) (p i)*x i)) L (𝓝 ((k+1:ℝ)/(2*(k+2)))) := by
  have hh := matched_limit hkl.le (hr.const_add 1) hw (fun i => (hd i).le) hx ht hm
  have he (i) : 0 < effective (d i) (p i) := by
    have := hd i
    have := hp i
    unfold effective
    positivity
  apply scale_ratio (by norm_num : (0:ℝ)<2) he hx root
  simpa only [effective_drift (hp _),ite_eq_right hkl.ne,add_zero] using hh

end Mediation.RingProbe
