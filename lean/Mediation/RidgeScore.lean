import Mediation.RidgeBins

/-! Conditional gain over the local score, measured in units of two.
The three labels refer to the momentum edges x-1, x, x+1 for 0<x<1/2.
The formulas are evaluated for arbitrary nonnegative trial directions. -/

noncomputable section
namespace Mediation.Ridge
open Real
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

def den (p q : ℝ) := 1+p^2+q^2
def left (p q : ℝ) := (-1-2*p^2+2*V*p*q)/den p q
def mid (p q : ℝ) := (-p^2-2*q^2+2*V*q)/den p q
def right (p q : ℝ) := -1/den p q
def coord (p : ℕ) := (p:ℝ)/scale
def choice (i : ℕ) := proposal (mass (2*i+1)) (mass (2*step-(2*i+1))) 4
def P (i : ℕ) := coord (choice i).1
def Q (i : ℕ) := coord (choice i).2
def segment (i : ℕ) :=
  bin (2*step-(2*i+1))*left (P i) (Q i) + bin (2*i+1)*mid (P i) (Q i) +
    bin (2*step+(2*i+1))*right (P i) (Q i)

theorem den_pos (p q : ℝ) : 0 < den p q := by unfold den; positivity

theorem coord_nonneg (p : ℕ) : 0 ≤ coord p :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem gains {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |left p q| ≤ 2 ∧ |mid p q| ≤ 2 ∧ |right p q| ≤ 2 := by
  obtain ⟨hv,hv',hv''⟩ := rate_bounds
  have h0 := hv.trans hv'
  have h₁ := mul_le_mul_of_nonneg_right hv'' hq
  have h₂ := mul_le_mul_of_nonneg_right hv'' (mul_nonneg hp hq)
  have h₃ := mul_nonneg h0 (mul_nonneg hp hq)
  have h₄ := mul_nonneg h0 hq
  simp only [left,mid,right,abs_div,abs_of_pos (den_pos p q),div_le_iff₀ (den_pos p q),
    abs_le]
  unfold den
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [h₁,h₂,h₃,h₄,sq_nonneg p,sq_nonneg q,sq_nonneg (p-q),sq_nonneg (1-q)]

theorem charge {j : ℕ} (hj : j ≤ 12288) {a : ℝ} (ha : |a| ≤ 2) :
    2*δ*(unit (mass j)*a-4/10^11) ≤ bin j*a := by
  have hh := mul_le_mul (bin_bounds hj) ha (abs_nonneg _) (by have := delta_pos; positivity)
  rw [← abs_mul] at hh
  linarith only [(abs_le.mp hh).1]

private theorem boost_value (R L p q : ℕ) :
    unit (boost R L p q) ≤
      (2*v*coord q*(unit R + unit L*coord p))/den (coord p) (coord q) := by
  have hh := (floor_unit (2*rate*q*(R*scale+L*p))
    (show 0<scale*(scale^2+p^2+q^2) by have : 0<scale := (by decide); positivity)).1
  apply hh.trans_eq
  unfold unit v coord den
  push_cast
  have hb : (0:ℝ) < base := by norm_num [base]
  have hs : (0:ℝ) < scale := by norm_num [scale]
  field_simp

private theorem cost_value (R L T p q : ℕ) :
    (unit R*(coord p^2+2*coord q^2)+unit L*(1+2*coord p^2)+unit T)/den (coord p) (coord q)
    ≤ unit (cost R L T p q) + unit 1 := by
  have hh := (floor_unit (R*(p^2+2*q^2)+L*(scale^2+2*p^2)+T*scale^2)
    (show 0<scale^2+p^2+q^2 by have : 0<scale := (by decide); positivity)).2
  apply le_trans _ hh
  apply le_of_eq
  unfold unit coord den
  push_cast
  have hb : (0:ℝ) < base := by norm_num [base]
  have hs : (0:ℝ) < scale := by norm_num [scale]
  field_simp

theorem direction (R L T p q : ℕ) :
    unit (boost R L p q) - unit (cost R L T p q) - unit 1 ≤
       unit L*left (coord p) (coord q) + unit R*mid (coord p) (coord q) +
         unit T*right (coord p) (coord q) := by
  have hp := coord_nonneg p
  have hq := coord_nonneg q
  have hr : 0 ≤ unit R := by unfold unit; positivity
  have hl : 0 ≤ unit L := by unfold unit; positivity
  have hv := rate_bounds.2.1
  have ht := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (2:ℝ)))
    (by positivity : 0 ≤ coord q*(unit R + unit L*coord p))) (den_pos (coord p) (coord q)).le
  unfold left mid right
  simp only [div_eq_mul_inv] at ht
  simp only [div_eq_mul_inv]
  have hu := boost_value R L p q
  have hd := cost_value R L T p q
  simp only [div_eq_mul_inv] at hu hd
  linarith only [ht,hu,hd]

theorem segment_bound {i : ℕ} (hi : i < 2048) :
    2*δ*(unit (trial i).1-unit (trial i).2-unit 1-12/10^11) ≤ segment i := by
  obtain ⟨hl,hm,hr⟩ := gains (p:=P i) (q:=Q i) (coord_nonneg _) (coord_nonneg _)
  have h₁ := charge (j:=2*step-(2*i+1)) (by unfold step; omega) hl
  have h₂ := charge (j:=2*i+1) (by omega) hm
  have h₃ := charge (j:=2*step+(2*i+1)) (by unfold step; omega) hr
  have he : unit (trial i).1 - unit (trial i).2 - unit 1 ≤
       unit (mass (2*step-(2*i+1)))*left (P i) (Q i) + unit (mass (2*i+1))*mid (P i) (Q i) +
       unit (mass (2*step+(2*i+1)))*right (P i) (Q i) :=
    direction _ _ _ (choice i).1 (choice i).2
  unfold segment
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left he delta_pos.le]

theorem total_bound {n : ℕ} (hn : n ≤ 2048) :
    2*δ*(unit (total n).1-unit (total n).2-n*(unit 1+12/10^11)) ≤
      ∑ i ∈ Finset.range n, segment i := by
  induction n with
  | zero => simp [total,unit]
  | succ n ih =>
    rw [Finset.sum_range_succ,total,Nat.cast_succ]
    have h₁ := ih (by omega)
    have h₂ := segment_bound (i:=n) hn
    simp only [unit,Nat.cast_add,add_div] at h₁ h₂ ⊢
    linarith only [h₁,h₂]

attribute [local irreducible] total

private theorem slack (a b : ℕ) (h : b+96*10^15 < a) :
    16/10^11 < 2*δ*(unit a-unit b-(2048:ℝ)*(unit 1+12/10^11)) := by
  have h' : (b:ℝ)+96*10^15 < a := by exact_mod_cast h
  norm_num [unit,base,δ,step]
  linarith only [h']

/-- Lower bound on half the unnormalised excess, on the positive folded
half-interval. The Gaussian tails lie outside this comparison. -/
theorem integrated_gain : 16/10^11 < ∑ i ∈ Finset.range 2048, segment i := by
  apply lt_of_lt_of_le _ (total_bound (n:=2048) le_rfl)
  rw [Nat.cast_ofNat]
  exact slack (total 2048).1 (total 2048).2 integer_margin

end Mediation.Ridge
