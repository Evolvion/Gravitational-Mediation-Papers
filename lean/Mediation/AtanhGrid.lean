import Mediation.Geometry
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Directed integer bounds on inverse hyperbolic tangents in the one-pair
constants. All scaled divisions round down. One unit per term and a uniform
tail unit are charged on the upper side. -/

namespace Mediation.AtanhGrid
set_option maxHeartbeats 1400000

def base : ℕ := 10^23
def tick (u i : ℕ) := u^(2*i+1)*base / (base^(2*i+1)*(2*i+1))
def subtotal (u : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => subtotal u i + tick u i

noncomputable section
def realOf (u : ℕ) := (u : ℝ)/(base : ℝ)
def term (x : ℝ) (i : ℕ) := x^(2*i+1)/(2*(i:ℝ)+1)

theorem base_pos : 0 < (base:ℝ) := by norm_num [base]

theorem floor_term (u i : ℕ) :
    (tick u i : ℝ) ≤ base * term (realOf u) i ∧
    (base:ℝ) * term (realOf u) i ≤ (tick u i:ℝ) + 1 := by
  let a := u^(2*i+1)*base
  let b := base^(2*i+1)*(2*i+1)
  have hp := base_pos
  have hb : 0 < b := by unfold b base; positivity
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have he : (base:ℝ) * term (realOf u) i = (a:ℝ)/b := by
    unfold term realOf a b
    push_cast
    rw [div_pow]
    field_simp
  rw [he]
  refine ⟨Nat.cast_div_le,(div_le_iff₀ hb').mpr ?_⟩
  have h : a < (a/b+1)*b := by rw [mul_comm]; exact Nat.lt_mul_div_succ a hb
  change (a:ℝ) ≤ ((↑(a/b):ℝ)+1)*b
  exact_mod_cast h.le

theorem floor_sum (u n : ℕ) :
    (subtotal u n : ℝ) ≤ base * (∑ i ∈ Finset.range n, term (realOf u) i) ∧
    (base:ℝ) * (∑ i ∈ Finset.range n, term (realOf u) i) ≤ (subtotal u n : ℝ) + n := by
  induction n with
  | zero => simp [subtotal]
  | succ n ih =>
    rw [subtotal,Finset.sum_range_succ,mul_add]
    push_cast
    constructor <;> linarith only [ih,floor_term u n]

theorem grid (u : ℕ) (hu : realOf u ≤ 1/3) :
    realOf (subtotal u 24) ≤ Real.artanh (realOf u) ∧
    Real.artanh (realOf u) ≤ realOf (subtotal u 24+25) := by
  have h0 : 0 ≤ realOf u := by unfold realOf base; positivity
  have h1 : realOf u < 1 := by linarith
  have h := floor_sum u 24
  rw [Real.artanh_eq_half_log (by constructor <;> linarith : realOf u ∈ Set.Icc (-1) 1)]
  have l := Real.sum_range_le_log_div h0 h1 24
  have r := Real.log_div_le_sum_range_add h0 h1 24
  have err : (realOf u)^(2*24+1) / (1-(realOf u)^2) ≤ 1/(base:ℝ) := by
    apply le_trans (b:=(1/3:ℝ)^49/(1-(1/3:ℝ)^2))
    · exact div_le_div₀ (by positivity) (pow_le_pow_left₀ h0 hu 49)
        (by norm_num) (sub_le_sub_left (pow_le_pow_left₀ h0 hu 2) 1)
    · norm_num [base]
  constructor
  · apply le_trans _ l
    change (subtotal u 24:ℝ) / base ≤ _
    rw [div_le_iff₀ base_pos,mul_comm]
    exact h.1
  · apply r.trans
    unfold term at h
    change _ ≤ (↑(subtotal u 24+25) : ℝ)/base
    rw [le_div_iff₀ base_pos]
    push_cast
    have he := (le_div_iff₀ base_pos).mp err
    norm_num at h
    linarith only [h.2,he]

theorem bracket {x : ℝ} {a b : ℕ} (ha : realOf a ≤ x) (hb : x ≤ realOf b)
    (hu : realOf b ≤ 1/3) :
    realOf (subtotal a 24) ≤ Real.artanh x ∧
    Real.artanh x ≤ realOf (subtotal b 24+25) := by
  have hz : 0 ≤ realOf a := by unfold realOf base; positivity
  exact ⟨(grid a (ha.trans (hb.trans hu))).1.trans
      (Real.artanh_le_artanh (by linarith) (by linarith) ha),
    (Real.artanh_le_artanh (by linarith) (by linarith) hb).trans (grid b hu).2⟩

end
end Mediation.AtanhGrid
