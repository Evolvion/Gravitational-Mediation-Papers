import Mediation.ScalarData

/-! The table lookup reproduces the chosen rule on its whole active
grid. Directed roundoff lemmas include signed floor division, which is
needed for D when its coefficients cross zero. -/

noncomputable section
namespace Mediation.Planes.ScalarTest
open Mediation.Cell (indices pop splineError)
set_option maxHeartbeats 2600000

theorem tabulate_eq (n m : ℤ) (f : ℤ → ℕ) {j : ℤ} (hj : j ∈ grid n m) :
    lookup m (tabulate n m f) j = f j := by
  rw [grid,Finset.mem_Ico] at hj
  have e : (j+m).toNat < (2*m+n).toNat := by omega
  simp only [lookup,tabulate,List.getElem?_toArray,List.getElem?_map,List.getElem?_range e,
    Option.map_some,Option.getD_some]
  congr 1
  omega

theorem choose_pos (Q : ℕ) (n m : ℤ) (p r : ℕ) (f : ℤ → ℕ) (A steps : ℕ) :
    ∀ j ∈ grid n m, 0 < choose Q n m p r f A steps j := by
  intro j hj
  cases steps with
  | zero =>
    rw [choose,updates,tabulate_eq _ _ _ hj]
    exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  | succ k =>
    rw [choose,updates,tabulate_eq _ _ _ hj]
    exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem ceilQuot_mul (a : ℕ) {b : ℕ} (h : 0 < b) : a ≤ b*ceilQuot a b := by
  have e := Nat.div_add_mod (a+b-1) b
  have p := Nat.mod_lt (a+b-1) h
  unfold ceilQuot
  omega

theorem ceilQuot_real (a : ℕ) {b : ℕ} (h : 0 < b) :
    (a:ℝ)/(b:ℝ) ≤ (ceilQuot a b:ℝ) := by
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast ceilQuot_mul a h

theorem floor_real (a : ℤ) {b Q : ℕ} (hb : 0 < b) (hq : 0 < Q) :
    |((a:ℝ)/b)/(Q:ℝ) - ((a/(b:ℤ):ℤ):ℝ)/Q| ≤ 1/(Q:ℝ) := by
  have p : 0 < (b:ℤ) := by exact_mod_cast hb
  have l : ((a/(b:ℤ):ℤ):ℝ)*(b:ℝ) ≤ (a:ℝ) := by
    exact_mod_cast Int.ediv_mul_le a p.ne'
  have r : (a:ℝ) ≤ (((a/(b:ℤ):ℤ):ℝ)+1)*(b:ℝ) := by
    have e : a ≤ (a/(b:ℤ)+1)*b := by
      linarith only [Int.emod_lt_of_pos a p,Int.mul_ediv_add_emod a b]
    exact_mod_cast e
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (Q:ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have pl := (le_div_iff₀ (by positivity : 0 < (b:ℝ))).mpr l
  have pr := (div_le_iff₀ (by positivity : 0 < (b:ℝ))).mpr r
  exact abs_le.mpr ⟨by linarith only [pl],by linarith only [pr]⟩

theorem floor_nat (a : ℕ) {b Q : ℕ} (hb : 0 < b) (hq : 0 < Q) :
    |((a:ℝ)/b)/(Q:ℝ) - ((↑(a/b):ℤ):ℝ)/Q| ≤ 1/(Q:ℝ) := by
  rw [Int.natCast_ediv]
  simpa only [Int.cast_natCast] using floor_real a hb hq

theorem abs_square_cast (z : ℤ) : (z.natAbs:ℝ)^2 = (z:ℝ)^2 := by
  have e := congrArg (fun t : ℤ => (t:ℝ)) (Int.natAbs_sq z)
  simp only [Int.cast_pow,Int.cast_natCast] at e
  exact e

end Mediation.Planes.ScalarTest
