import Mediation.DisplacementVacuum

/-! The leading coherence follows by evaluating a finite continuous
overlap expression at zero radius. No division at the singular radius
is needed. -/

noncomputable section
namespace Mediation.Displacement
open Finset Filter Mediation.Krylov Mediation.Field Mediation.Fock
open scoped ComplexConjugate InnerProductSpace Topology
set_option maxHeartbeats 3200000

def arm (k : ℕ) (b : Bit) := atoms (uniform (k+2)) (ringReadout k b)

def transfer (k : ℕ) (x : ℝ) :=
  ∑ i, ∑ j, gaussian (locations k x i) (locations k x j) *
    (conj (phase k j) - conj (phase k i)) * ⟪arm k 0 j,arm k 1 i⟫_ℂ

theorem transfer_entry (k : ℕ) (x : ℝ) :
    (ringChannel k x).block 1 0 1 0 = (Real.sqrt x : ℂ) * transfer k x := by
  change entry (locations k x) (uniform (k+2)) (ringReadout k 1) (ringReadout k 0) 1 0 = _
  rw [entry,show root 1 = 1 by simp [root],show root 0 = 1 by simp [root],
    mul_one,div_one,raw,transfer,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [overlap,kernel,Nat.cast_zero,zero_mul,pow_zero,mul_one,zero_sub,map_sub,
    arm,locations,map_mul,Complex.conj_ofReal]
  ring

theorem arm_sum (k : ℕ) (b : Bit) : ∑ i, arm k b i = ringReadout k b (uniform (k+2)) := by
  have he := sampled_mask (phase k) (uniform (k+2)) (ringReadout k b) univ 0 0
  rw [mask_univ,sampled,show label (phase k) (uniform (k+2)) 0 0 = uniform (k+2)
    from character_zero k] at he
  simpa only [arm,pow_zero,one_mul,one_smul] using he.symm

theorem arm_const (k : ℕ) : ∑ i, arm k 0 i = uniform (k+2) ∧ ∑ i, arm k 1 i = 0 := by
  have he := character_miss k 0 (by omega)
  rw [character_zero] at he
  simp [arm_sum,ringReadout,reset_zero,reset_one,he]

theorem arm_hit (k : ℕ) : ∑ i, conj (phase k i) • arm k 1 i = uniform (k+2) := by
  have he := sampled_mask (phase k) (uniform (k+2)) (ringReadout k 1) univ 1 0
  rw [mask_univ,sampled] at he
  simp only [Complex.star_def,pow_one,pow_zero,mul_one] at he
  unfold arm
  rw [← he]
  change ringReadout k 1 (character k 1 0) = _
  rw [ringReadout,reset_one,inner_unit (character_norm _ _ _),one_smul]

theorem transfer_zero (k : ℕ) : transfer k 0 = -1 := by
  have h₀ (i : Idx (k+2)) : locations k 0 i = 0 := by simp [locations]
  simp only [transfer,h₀,gaussian_self,one_mul,sub_mul,sum_sub_distrib]
  have h1 : (∑ i, ∑ j, conj (phase k j) * ⟪arm k 0 j,arm k 1 i⟫_ℂ) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← mul_sum,← inner_sum,(arm_const k).2,inner_zero_right,mul_zero]
    simp
  rw [h1,zero_sub]
  simp_rw [← mul_sum,← sum_inner,← inner_smul_right,← inner_sum,
    (arm_const k).1,arm_hit k,inner_unit (uniform_norm _)]

theorem transfer_continuous (k : ℕ) : Continuous (transfer k) := by
  unfold transfer gaussian locations
  fun_prop

theorem transfer_norm (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖(ringChannel k x).block 1 0 1 0‖^2 = x * ‖transfer k x‖^2 := by
  rw [transfer_entry,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt hx]

end Mediation.Displacement
