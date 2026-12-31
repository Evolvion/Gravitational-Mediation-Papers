import Mediation.DisplacementCenter

/-! The discarded-mode sum equals a finite overlap expression, for any
linear output block of the decoder. This derives the common-center
identity for every subset of labels. -/

noncomputable section
namespace Mediation.Displacement
open Finset Mediation.Krylov
open scoped ComplexConjugate InnerProductSpace
set_option maxHeartbeats 3200000

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def wave (a : Points n) (w : Register n) (c : ℂ) (D : Register n →ₗ[ℂ] E) (k h : ℕ) :=
  amplitude (sampled (shifted a c) (weights a w c) D) k h

def raw (a : Points n) (w : Register n) (D G : Register n →ₗ[ℂ] E) (k l : ℕ) :=
  ∑ i, ∑ j, overlap (a i) (a j) k l * ⟪atoms w G j, atoms w D i⟫_ℂ

theorem wave_eq (a : Points n) (w : Register n) (c : ℂ) (D : Register n →ₗ[ℂ] E)
    (k h : ℕ) :
    wave a w c D k h = ∑ i, centered (a i) c k h • atoms w D i := by
  have he (p l : ℕ) : sampled (shifted a c) (weights a w c) D p l =
      ∑ i, (conj (a i-c)^p * (a i-c)^l * gaussian (a i) c) • atoms w D i := by
    rw [← mask_univ (weights a w c),sampled_mask]
    apply sum_congr rfl
    intro i _
    simp only [shifted,Complex.star_def,atoms,weights,smul_smul,mul_assoc]
  simp only [wave,amplitude,he,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [centered,poly,mul_sum,Finset.sum_smul]
  apply sum_congr rfl
  intro j _
  rw [part,neg_eq_neg_one_mul (conj _),mul_pow]
  congr 1
  ring

theorem raw_sum (a : Points n) (w : Register n) (c : ℂ)
    (D G : Register n →ₗ[ℂ] E) (k l : ℕ) :
    HasSum (fun h => ⟪wave a w c G l h,wave a w c D k h⟫_ℂ / (h.factorial:ℂ))
      (raw a w D G k l) := by
  have hh := hasSum_sum (s:=univ) (fun i _ =>
    hasSum_sum (s:=univ) (fun j _ => (overlap_sum (a i) (a j) c k l).mul_right
      ⟪atoms w G j,atoms w D i⟫_ℂ))
  apply hh.congr_fun
  intro h
  rw [wave_eq,wave_eq,inner_sum,sum_div]
  apply sum_congr rfl
  intro i _
  rw [sum_inner,sum_div]
  apply sum_congr rfl
  intro j _
  rw [inner_smul_left,inner_smul_right]
  ring

def root (k : ℕ) : ℂ := Real.sqrt k.factorial

theorem root_sq (k : ℕ) : root k * root k = (k.factorial:ℂ) := by
  rw [root,← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),Complex.ofReal_natCast]

theorem root_star (k : ℕ) : conj (root k) = root k := Complex.conj_ofReal _

theorem root_ne (k : ℕ) : root k ≠ 0 := by
  have hh : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  rw [← root_sq] at hh
  exact left_ne_zero_of_mul hh

def entry (a : Points n) (w : Register n) (D G : Register n →ₗ[ℂ] E) (k l : ℕ) :=
  raw a w D G k l / (root k * root l)

def output (a : Points n) (w : Register n) (c : ℂ) (D : Register n →ₗ[ℂ] E) (k h : ℕ) :=
  (root k * root h)⁻¹ • wave a w c D k h

theorem entry_sum (a : Points n) (w : Register n) (c : ℂ)
    (D G : Register n →ₗ[ℂ] E) (k l : ℕ) :
    HasSum (fun h => ⟪output a w c G l h,output a w c D k h⟫_ℂ)
      (entry a w D G k l) := by
  apply ((raw_sum a w c D G k l).div_const (root k * root l)).congr_fun
  intro h
  rw [output,output,inner_smul_left,inner_smul_right,map_inv₀,map_mul,root_star,root_star,
    ← root_sq h]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem prob_sum (a : Points n) (w : Register n) (c : ℂ)
    (D : Register n →ₗ[ℂ] E) (k : ℕ) :
    HasSum (probTerm (sampled (shifted a c) (weights a w c) D) k)
      (entry a w D D k k).re := by
  have hh := (entry_sum a w c D D k k).map Complex.reCLM Complex.reCLM.continuous
  apply hh.congr_fun
  intro h
  symm
  change (⟪output a w c D k h,output a w c D k h⟫_ℂ).re = _
  rw [output,inner_smul_left,inner_smul_right,map_inv₀,map_mul,root_star,root_star,
    ← mul_assoc,← mul_inv,show root k * root h * (root k * root h) =
      root k * root k * (root h * root h) by ring,root_sq,root_sq,inner_self_eq_norm_sq_to_K,
      probTerm,wave]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_mul,
    ← Complex.ofReal_inv,Complex.re_ofReal_mul]
  change _ * (((‖amplitude (sampled (shifted a c) (weights a w c) D) k h‖:ℂ) ^ 2).re) = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]
  ring

end Mediation.Displacement
