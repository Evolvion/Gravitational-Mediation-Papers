import Mediation.DisplacementRing

/-! Vacuum firing needs at least N−1 discarded photons on the regular
polygon. Bounding the remaining occupations by a geometric series is
sufficient to keep the sharp factorial coefficient. -/

noncomputable section
namespace Mediation.Displacement
open Finset Mediation.Krylov Mediation.Field Mediation.Fock
open scoped ComplexConjugate InnerProductSpace
set_option maxHeartbeats 2600000

def source (k : ℕ) (x : ℝ) :=
  sampled (shifted (locations k x) 0) (weights (locations k x) (uniform (k+2)) 0)
    (ringReadout k 1)

theorem source_sum (k : ℕ) (x : ℝ) :
    HasSum (probTerm (source k x) 0) (vacuum (ringChannel k x)) :=
  prob_sum _ _ _ _ _

theorem equal_gaussian (k : ℕ) (x : ℝ) (i j : Idx (k+2)) :
    gaussian (locations k x i) 0 = gaussian (locations k x j) 0 := by
  simp only [gaussian,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp [locations,phase_norm]

theorem source_eq (k : ℕ) (x : ℝ) (h : ℕ) :
    source k x 0 h = (((Real.sqrt x:ℂ)^h * gaussian (locations k x 0) 0)) •
      ringReadout k 1 (character k 0 h) := by
  rw [source,sampled,← map_smul]
  congr 1
  ext i
  simp only [label,character,weights,Krylov.shifted,sub_zero,pow_zero,one_mul,PiLp.smul_apply,
    smul_eq_mul,equal_gaussian k x i 0]
  rw [locations,mul_pow]
  ring

theorem source_zero (k : ℕ) (x : ℝ) (h : ℕ) (hh : h < k+2) :
    probTerm (source k x) 0 h = 0 := by
  rw [vacuum_component,source_eq,ringReadout,reset_one,character_miss k h hh]
  simp

theorem source_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (h : ℕ) :
    probTerm (source k x) 0 h ≤ x^h / h.factorial := by
  rw [vacuum_component,source_eq,norm_smul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he := (decoder_bound (ring_decoder k) 1 (character k 0 h)).trans_eq (character_norm _ _ _)
  apply (pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right (by positivity) he) 2).trans
  apply (pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right (by positivity) (gaussian_bound _ _)) 2).trans_eq
  rw [← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt hx]

theorem vacuum_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    vacuum (ringChannel k x) ≤ x^(k+2) / ((k+2).factorial:ℝ) * (1-x)⁻¹ := by
  have hh := (hasSum_nat_add_iff' (k+2)).mpr (source_sum k x)
  rw [sum_eq_zero (fun h hh => source_zero k x h (mem_range.mp hh)),sub_zero] at hh
  apply hasSum_le _ hh ((hasSum_geometric_of_lt_one hx hu).mul_left _)
  intro j
  apply (source_le k hx (j+(k+2))).trans
  rw [pow_add,mul_comm (x^j),div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast Nat.factorial_le (show k+2 ≤ j+(k+2) by omega))

theorem vacuum_profile (k : ℕ) {x d : ℝ} (hx : 0 < x) (hu : x < 1)
    (he : x^(k+1) = ((k+1).factorial:ℝ)*d) :
    vacuum (ringChannel k x) ≤ d*x * ((1-x)⁻¹/(k+2:ℝ)) := by
  apply (vacuum_le k hx.le hu).trans_eq
  rw [pow_succ x (k+1),he,Nat.factorial_succ (k+1)]
  push_cast
  field_simp
  ring

end Mediation.Displacement
