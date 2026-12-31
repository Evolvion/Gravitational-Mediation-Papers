import Mediation.ArcRates

/-! Completing the square on the full infinite block. Only the
zeroth coordinate of the positive sign needs a cancellation. -/

noncomputable section
namespace Mediation.ArcPoly
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

variable {g : Mesh}

def loan (g : Mesh) (b : Bool) (j : ℕ) :=
  gamma g b + if j ≤ g.J then delta g b j else 0

def retained (h : Valid g) (b : Bool) (m : ℕ) (z : Modes) :=
  ∑ j ∈ Finset.range (g.J+1), if m ≤ j then
    delta g b j * (transform (2*m) (disk h) z (j-m))^2 else 0

def charge (h : Valid g) (b : Bool) (m : ℕ) (z : Modes) :=
  gamma g b * ‖z‖^2 + retained h b m z

theorem loan_ge (h : Valid g) (b : Bool) (j : ℕ) : 1 / rate g b j ≤ loan g b j := by
  by_cases hj : j ≤ g.J
  · rw [loan,ite_eq_left hj,delta,add_sub_cancel]
    exact rounded_ge h b j
  · rw [loan,ite_eq_right hj,add_zero]
    exact tail_ge h b j (by omega)

theorem shift_sum (f : ℕ → ℝ) (m L : ℕ) :
    HasSum (fun i => if m+i ≤ L then f (m+i) else 0)
      (∑ j ∈ Finset.range (L+1), if m ≤ j then f j else 0) := by
  let z (j i : ℕ) := if m+i = j then f j else 0
  have hh (j : ℕ) : HasSum (z j) (if m ≤ j then f j else 0) := by
    by_cases hj : m ≤ j
    · rw [ite_eq_left hj]
      apply (hasSum_ite_eq (j-m) (f j)).congr_fun
      intro i
      simp only [z,show m+i = j ↔ i = j-m by omega]
    · rw [ite_eq_right hj]
      apply hasSum_zero.congr_fun
      intro i
      simp [z,show m+i ≠ j by omega]
  apply (hasSum_sum (s := Finset.range (L+1)) (f := z) (fun j _ => hh j)).congr_fun
  intro i
  simp [z]

theorem charge_series (h : Valid g) (b : Bool) (m : ℕ) (z : Modes) :
    HasSum (fun i => loan g b (m+i) * transform (2*m) (disk h) z i ^ 2)
      (charge h b m z) := by
  let v := transform (2*m) (disk h) z
  have hh := shift_sum (fun j => delta g b j * v (j-m)^2) m g.J
  have hs := (squares (transform (2*m) (disk h) z)).mul_left (gamma g b)
  rw [LinearIsometry.norm_map] at hs
  apply (hs.add hh).congr_fun
  intro i
  simp only [loan,add_mul,Nat.add_sub_cancel_left,v]
  split <;> simp

theorem complete_square (h : Valid g) (b : Bool) (j : ℕ) (x z c : ℝ)
    (hz : b = false → j = 0 → rate g b j * x + c*z = 0) :
    0 ≤ rate g b j * x^2 + 2*c*(x*z) + c^2*(loan g b j * z^2) := by
  have he : rate g b j * x^2 + 2*c*(x*z) + c^2*((1/rate g b j)*z^2) =
      (rate g b j * x + c*z)^2 / rate g b j := by
    have := rate_ne h b j
    field_simp
    ring
  have hh : 0 ≤ (rate g b j * x + c*z)^2 / rate g b j := by
    by_cases hm : b = true ∨ 0 < j
    · exact div_nonneg (sq_nonneg _) (rate_pos h _ _ hm).le
    obtain ⟨hb,hj⟩ := not_or.mp hm
    rw [hz (Bool.eq_false_iff.mpr hb) (Nat.eq_zero_of_not_pos hj)]
    simp
  rw [← he] at hh
  exact hh.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (loan_ge h b j) (sq_nonneg _))
      (sq_nonneg _)) _)

theorem block_square (h : Valid g) (b : Bool) (m : ℕ) (x z : Modes) (c : ℝ)
    (hz : b = false → m = 0 → rate g b 0 * transform (2*m) (disk h) x 0 +
      c * transform (2*m) (disk h) z 0 = 0) :
    0 ≤ lambda * ‖x‖^2 - (sign b:ℝ) * ⟪block (2*m) (disk h) x,x⟫_ℝ +
      2*c*⟪x,z⟫_ℝ + c^2*charge h b m z := by
  let U := transform (2*m) (disk h)
  have he := (squares (U x)).mul_left lambda
  rw [LinearIsometry.norm_map] at he
  have hd := (dot (U x) (U z)).mul_left (2*c)
  rw [LinearIsometry.inner_map_map] at hd
  apply ((((he.sub ((form (2*m) (disk h) x x).mul_left (sign b:ℝ))).add hd).add
    ((charge_series h b m z).mul_left (c^2)))).nonneg
  intro i
  have hh := complete_square h b (m+i) (U x i) (U z i) c (by
    intro hb hi
    have hm : m = 0 := by omega
    rw [show i = 0 by omega,show m+0 = 0 by omega]
    exact hz hb hm)
  have hv : value (2*m) (disk h) i = u g ^ (2*(m+i)+1) := by
    rw [value, ← pow_mul, ← pow_add,show 2*m+1+2*i = 2*(m+i)+1 by omega]
    rfl
  rw [hv]
  unfold rate at hh
  unfold U at *
  linarith only [hh]

end Mediation.ArcPoly
