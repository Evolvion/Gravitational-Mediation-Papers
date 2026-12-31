import Mediation.SqueezedState

/-! Identification of the shell series with the trusted Bell excess
of the positive normalized output. The regrouping of the infinite sum
is justified by absolute summability over both number indices. -/

noncomputable section
namespace Mediation.Fock
open scoped Matrix ComplexOrder Kronecker Topology ComplexConjugate
open Matrix Mediation.Field Finset Filter
set_option maxHeartbeats 1900000

def bell : Pair Bit Bit →ₗ[ℝ] ℝ where
  toFun Y := ((∑ p : Bit × Bit, Y (p.1,p.1) (p.2,p.2)).re - Y.trace.re)/2
  map_add' X Y := by
    simp only [Matrix.add_apply,sum_add_distrib,Complex.add_re,Matrix.trace_add]
    ring
  map_smul' t X := by
    simp only [Matrix.smul_apply,← Finset.smul_sum,Matrix.trace_smul,Complex.smul_re,
      smul_eq_mul,RingHom.id_apply]
    ring

theorem bell_excess {Y : Pair Bit Bit} (h : Y.IsHermitian) : bell Y = excess Y 1 := by
  have he : conj (Y (0,0) (1,1)) = Y (1,1) (0,0) := h.apply _ _
  simp [bell,Matrix.trace,excess,Fintype.sum_prod_type,Bit,Fin.sum_univ_two,← he]
  ring

variable (A B : Channel)

theorem term_bell (i j : ℕ) :
    bell (A.block i j ⊗ₖ B.block i j) = term A B i j := by
  change ((∑ p : Bit × Bit, A.block i j p.1 p.2 * B.block i j p.1 p.2).re -
    (A.block i j ⊗ₖ B.block i j).trace.re)/2 = _
  rw [Matrix.trace_kronecker,A.tp,B.tp,term,contraction]
  split <;> simp

theorem pair_bell (q : ℝ) (i j : ℕ) :
    bell (pairTerm A B q (i,j)) = q^(i+j) * term A B i j := by
  rw [pairTerm,map_smul,smul_eq_mul,term_bell,pow_add]

theorem regroup {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    (∑' s, f s) = ∑' n, ∑ i ∈ range (n+1), f (i,n-i) := by
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A:=ℕ)
  have he := e.summable_iff.mpr hf
  rw [← e.tsum_eq f]
  change (∑' s, (f ∘ e) s) = _
  rw [he.tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
  apply tsum_congr
  intro n
  rw [tsum_fintype]
  change (∑ s : ↑(antidiagonal n), f s.val) = _
  rw [sum_coe_sort,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem score_eq {q : ℝ} (hq : 0 ≤ q) (hu : q < 1) :
    excess (finalState A B q) 1 = score A B q := by
  have hs := (pair_summable A B hq hu).hasSum.map bell bell.continuous_of_finiteDimensional
  rw [← bell_excess (final_positive A B hq hu).isHermitian,
    finalState,map_smul,smul_eq_mul,← hs.tsum_eq,regroup hs.summable,score]
  apply congrArg ((1-q^2) * ·)
  apply tsum_congr
  intro n
  rw [weighted,shell,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [Function.comp_apply,pair_bell,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

/-- End-to-end state interpretation and a finite channel-independent
remainder for the upper estimate. -/
theorem state_bound (ha : VacuumBasis A) {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1/4) :
    (finalState A B q).PosSemidef ∧ (finalState A B q).trace = 1 ∧
    excess (finalState A B q) 1 ≤ (1-q^2) * (-(vacuum A+vacuum B)/2 +
      vacuum A*vacuum B + q*overlap A B 1 + q^2*overlap A B 2 + 16*q^3) := by
  have h : q < 1 := by linarith
  exact ⟨final_positive A B hq h,final_trace A B hq h,
    (score_eq A B hq h).trans_le (pure_bound A B ha hq hu)⟩

end Mediation.Fock
