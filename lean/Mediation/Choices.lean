import Mediation.Detector

/-! Paper III, Theorems 12 and 14. Exact optimization of the leading
functions for any fixed choice count. The small-error reductions from
quantum channels to these functions are separate analytic arguments. -/

noncomputable section
namespace Mediation.Choices
open Set Filter
set_option maxHeartbeats 1300000

/-- Tangent inequality with an integer exponent. -/
theorem power_tangent {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (n : ℕ) :
    (n+1 : ℝ)*t^n*x ≤ x^(n+1) + (n:ℝ)*t^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih hx
    have slack := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (n+1:ℝ) by positivity)
      (pow_nonneg ht n)) (sq_nonneg (x-t))
    rw [Nat.cast_succ, pow_succ t (n+1), pow_succ t n, pow_succ x (n+1)]
    rw [pow_succ t n] at h
    linarith only [h,slack]

/-- n = N-2. The variable x is a squared radius. -/
def leading (n : ℕ) (d x : ℝ) := d*x - x^(n+1)/((n+1).factorial : ℝ)

/-- The root equation avoids evaluating a fractional power at zero. -/
theorem optimal {n : ℕ} {d t : ℝ} (ht : 0 ≤ t) (root : t^n = (n.factorial:ℝ)*d) :
    IsGreatest (leading n d '' Ici 0) ((n:ℝ)*d*t/(n+1)) := by
  have hp : (0:ℝ) < n.factorial := by positivity
  constructor
  · refine ⟨t,ht,?_⟩
    unfold leading
    rw [pow_succ, root, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · rintro _ ⟨x,hx,rfl⟩
    have h := power_tangent (show 0 ≤ x from hx) ht n
    rw [pow_succ t, root] at h
    unfold leading
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    linarith only [h]

theorem three {d : ℝ} (hd : 0 ≤ d) :
    IsGreatest (leading 1 d '' Ici 0) (d^2/2) := by
  have h := optimal (n:=1) (d:=d) hd (by norm_num)
  convert h using 1
  norm_num
  ring

theorem four {d : ℝ} (hd : 0 ≤ d) :
    IsGreatest (leading 2 d '' Ici 0) (2*d*Real.sqrt (2*d)/3) := by
  have h := optimal (n:=2) (d:=d) (Real.sqrt_nonneg (2*d))
    (by rw [Real.sq_sqrt (by positivity)]; norm_num [Nat.factorial])
  convert h using 1
  norm_num

def effective (d p : ℝ) := 2*d + d^2/p

def unequal (n : ℕ) (d p a b : ℝ) :=
  d*a*b - p*(a-b)^2/2 - (a^2)^(n+1)/(2*((n+1).factorial : ℝ))

theorem mismatch (n : ℕ) (d a b : ℝ) {p : ℝ} (hp : 0 < p) :
    unequal n d p a b =
    leading n (effective d p) (a^2)/2 - p*(b-(1+d/p)*a)^2/2 := by
  unfold unequal leading effective
  have hf : (0:ℝ) < (n+1).factorial := by positivity
  field_simp
  ring

/-- An unrestricted response on one side achieves the one-variable
maximum at the specified amplitude ratio. -/
theorem optimal_unequal {n : ℕ} {d p t : ℝ} (hd : 0 ≤ d) (hp : 0 < p)
    (ht : 0 ≤ t) (root : t^n = (n.factorial:ℝ)*effective d p) :
    IsGreatest {w | ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ unequal n d p a b = w}
      ((n:ℝ)*effective d p*t/(n+1)/2) := by
  obtain ⟨⟨y,hy,he⟩,hmax⟩ := optimal ht root
  constructor
  · have hy' : 0 ≤ y := hy
    refine ⟨Real.sqrt y,(1+d/p)*Real.sqrt y,by positivity,by positivity,?_⟩
    rw [mismatch _ _ _ _ hp,sub_self,Real.sq_sqrt hy',he]
    ring
  · rintro w ⟨a,b,_,_,rfl⟩
    rw [mismatch _ _ _ _ hp]
    have h := hmax (show leading n (effective d p) (a^2) ∈ leading n (effective d p) '' Ici 0
      from ⟨a^2,sq_nonneg a,rfl⟩)
    linarith only [h,mul_nonneg hp.le (sq_nonneg (b-(1+d/p)*a))]

theorem three_against_four {d p : ℝ} (hd : 0 ≤ d) (hp : 0 < p) :
    IsGreatest {w | ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ unequal 1 d p a b = w} ((effective d p)^2/4) := by
  have h := optimal_unequal (n:=1) hd hp
    (show 0 ≤ effective d p by unfold effective; positivity) (by norm_num)
  convert h using 1
  norm_num
  ring

theorem doubling {d p : ℕ → ℝ} (hd : ∀ i, 0 < d i) (hp : ∀ i, 0 < p i)
    (h : Tendsto (fun i => d i / p i) atTop (nhds 0)) :
    Tendsto (fun i => (effective (d i) (p i)^2/4)/(d i^2/2)) atTop (nhds 2) := by
  have eq (i : ℕ) : (effective (d i) (p i)^2/4)/(d i^2/2) = (2+d i/p i)^2/2 := by
    have ha := hd i
    have hb := hp i
    unfold effective
    field_simp
    ring
  simp_rw [eq]
  have h' := ((tendsto_const_nhds (x:=(2:ℝ))).add h).pow 2
  convert h'.div_const 2 using 2
  norm_num

/-- On the pure squeezed curve the proposed small-noise extrapolation
would give a constant quarter, even as the input approaches the vacuum. -/
theorem pure_boundary {d : ℝ} (hd : 0 < d) (hu : d < 1/2) :
    effective d (d^2/(1-2*d)) = 1 := by
  have ht : 0 < 1-2*d := by linarith
  unfold effective
  field_simp
  ring

end Mediation.Choices
