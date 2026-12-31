import Mediation.HeraldMagnitude

/-! Twice the negativity is bounded by the cost of any pure ensemble.
The correction is a positive operator that makes the partial transpose
positive. Its trace is the negativity cost. -/

noncomputable section
namespace Mediation.Herald
open Matrix Set
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

def Correction (ρ : Native) (c : ℝ) : Prop :=
  ∃ B : Native, B.PosSemidef ∧ (pt ρ + B).PosSemidef ∧ 2*B.trace.re = c

theorem Correction.nonneg {ρ c} (h : Correction ρ c) : 0 ≤ c := by
  obtain ⟨B,hB,_,rfl⟩ := h
  exact mul_nonneg (by norm_num) (Complex.nonneg_iff.mp hB.trace_nonneg).1

theorem Correction.add {ρ σ c e} (h : Correction ρ c) (k : Correction σ e) :
    Correction (ρ+σ) (c+e) := by
  obtain ⟨B,hB,a,rfl⟩ := h
  obtain ⟨D,hD,b,rfl⟩ := k
  refine ⟨B+D,hB.add hD,?_,?_⟩
  · rw [pt_add,add_add_add_comm]
    exact a.add b
  rw [trace_add,Complex.add_re,mul_add]

theorem Correction.smul {ρ c t} (h : Correction ρ c) (ht : 0 ≤ t) :
    Correction (t • ρ) (t*c) := by
  obtain ⟨B,hB,a,rfl⟩ := h
  refine ⟨t • B,hB.smul ht,?_,?_⟩
  · rw [pt_smul,← smul_add]
    exact a.smul ht
  rw [trace_smul,Complex.smul_re,smul_eq_mul]
  ring

theorem correction_pure (A : Local) (ha : 0 < mass A) :
    Correction (projector A) (cost A) := by
  let X := pt (projector A)
  have h : IsSelfAdjoint X := pt_self (projector_pos A).isHermitian
  have n : (CFC.abs X - X).PosSemidef := by
    rw [Matrix.nonneg_iff_posSemidef.symm,CFC.abs_sub_self X h,two_smul]
    exact add_nonneg (CFC.negPart_nonneg X) (CFC.negPart_nonneg X)
  have p : (CFC.abs X + X).PosSemidef := by
    rw [Matrix.nonneg_iff_posSemidef.symm,CFC.abs_add_self X h,two_smul]
    exact add_nonneg (CFC.posPart_nonneg X) (CFC.posPart_nonneg X)
  refine ⟨(1/2:ℝ) • (CFC.abs X-X),n.smul (by norm_num),?_,?_⟩
  · have e : X + (1/2:ℝ) • (CFC.abs X-X) = (1/2:ℝ) • (CFC.abs X+X) := by module
    change (X + _).PosSemidef
    rw [e]
    exact p.smul (by norm_num)
  rw [trace_smul,trace_sub,Complex.smul_re,Complex.sub_re,smul_eq_mul]
  unfold X
  rw [pt_abs A ha,magnitude_trace,Complex.ofReal_re,pt_trace,mass_trace,Complex.ofReal_re,size]
  ring

def nativeNeg (ρ : Native) : ℝ := sInf {n | Correction ρ (2*n)}

theorem Correction.neg_le {ρ c} (h : Correction ρ c) : 2*nativeNeg ρ ≤ c := by
  have lo : BddBelow {n | Correction ρ (2*n)} := by
    refine ⟨0,fun n (a : Correction ρ (2*n)) => ?_⟩
    exact nonneg_of_mul_nonneg_right a.nonneg (by norm_num)
  have u : nativeNeg ρ ≤ c/2 :=
    csInf_le lo (show Correction ρ (2*(c/2)) by rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)])
  linarith

end Mediation.Herald
