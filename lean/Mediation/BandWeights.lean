import Mediation.BandGaussian
import Mediation.BandFast

/-! The integer node is a one-sided enclosure of the corrected
Gaussian at the half-lattice point. The proof covers both signs
of the index. -/

noncomputable section
namespace Mediation.Band
open Mediation.Cell Mediation.Planes
open Real

variable {d : ℚ} {t : ℕ}

theorem round_value (hd : 0 ≤ d) (hu : d ≤ 1/100) (ht : (t:ℝ)*(d:ℝ) ≤ 200) :
    ((Nodes.make d).value t:ℝ)/Q ≤
      fraction (height d) * fraction (raise (seed (d/4)) 28 t) * adjust d t ∧
    fraction (height d) * fraction (raise (seed (d/4)) 28 t) * adjust d t ≤
      ((Nodes.make d).value t:ℝ)/Q + 1/Q := by
  let v := Nodes.make d
  have hw : 0 < v.w := d.den_pos
  have hp : 0 < P := by norm_num [P]
  have h := floor_bounds (Q*v.z*raise v.b 28 t*v.poly t) (b := 6*v.w^2*P^2) (by positivity)
  have he : ((Q*v.z*raise v.b 28 t*v.poly t:ℕ):ℝ)/((6*v.w^2*P^2:ℕ):ℝ) =
      fraction (height d) * fraction (raise (seed (d/4)) 28 t) * adjust d t * Q := by
    push_cast
    rw [show (v.poly t:ℝ) = _ from cast_poly hd hu ht, fraction, fraction]
    have hw' : 0 < (v.w:ℝ) := by exact_mod_cast hw
    change _ * (6*(v.w:ℝ)^2*adjust d t) / _ = ((v.z:ℝ)/P)*((raise v.b 28 t:ℝ)/P)*_ * _
    field_simp
  rw [he] at h
  rw [value_eq,div_le_iff₀ Qpos,← add_div,le_div_iff₀ Qpos]
  exact h

theorem node_error (hd : 0 ≤ d) (hu : d ≤ 1/100) (ht : (t:ℝ)*(d:ℝ) ≤ 200) (hk : t < 2^28) :
    |((Nodes.make d).value t:ℝ)/Q - √((d:ℝ)/π)*rootValue d^t*adjust d t| ≤ 1/10^18 := by
  have h := node_bounds hd (by linarith) hk
  obtain ⟨hl,hr⟩ := adjust_range hd hu ht
  have l := mul_le_mul_of_nonneg_right h.1 hl
  have r := mul_le_mul_of_nonneg_right h.2 hl
  have m := round_value hd hu ht
  norm_num [Q] at m ⊢
  exact abs_le.mpr ⟨by linarith only [m,r,hr],by linarith only [m,l]⟩

def squareIndex (j : ℤ) := (2*j+1).natAbs^2

theorem squareIndex_eq (j : ℤ) : (squareIndex j:ℝ) = 4*knot j^2 := by
  rw [squareIndex,Nat.cast_pow,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,sq_abs,knot]
  push_cast
  ring

theorem weight_identity (d : ℚ) (j : ℤ) :
    exactWeight d j = √((d:ℝ)/π) * rootValue d ^ squareIndex j * adjust d (squareIndex j) := by
  rw [exactWeight,corrected_formula,density,adjust,rootValue,← exp_nat_mul,squareIndex_eq]
  rw [show 4*knot j^2*(-((d:ℝ)/4)) = -(d:ℝ)*knot j^2 by ring]
  ring

theorem index_range {j : ℤ} {m : ℕ} (hj : j ∈ indices m) :
    (2*j+1).natAbs < 2*m := by
  rw [indices,Finset.mem_Ico] at hj
  omega

theorem sample_error {j : ℤ} {m : ℕ} (hj : j ∈ indices m) (hm : m ≤ 8192)
    (hd : 0 ≤ d) (hu : d ≤ 1/100) (hs : (2*(m:ℚ))^2*d ≤ 200) :
    |((Nodes.make d).sample m j:ℝ)/Q - exactWeight d j| ≤ 1/10^18 := by
  have hz : squareIndex j < (2*m)^2 := Nat.pow_lt_pow_left (index_range hj) (by decide)
  have hk : squareIndex j < 2^28 := by
    apply hz.trans_le
    exact Nat.pow_le_pow_left (by omega : 2*m ≤ 2*8192) 2
  have ht : (squareIndex j:ℝ)*(d:ℝ) ≤ 200 := by
    have hh := (Nat.cast_le (α := ℝ)).mpr hz.le
    push_cast at hh
    apply (mul_le_mul_of_nonneg_right hh (Rat.cast_nonneg.mpr hd)).trans
    simpa using (Rat.cast_le (K := ℝ)).mpr hs
  rw [indices,Finset.mem_Ico] at hj
  rw [Nodes.sample,ite_eq_left hj,weight_identity]
  exact node_error hd hu ht hk

end Mediation.Band
