import Mediation.Squeezed
import Mathlib.Analysis.Matrix.Normed

/-! The density matrix of the squeezed-vacuum output under any two
number-basis channels. Finite square truncations are positive by a
compression of the tensor product of the two finite Choi matrices. -/

noncomputable section
namespace Mediation.Fock
open scoped Matrix ComplexOrder Kronecker Topology Matrix.Norms.Elementwise
open Matrix Mediation.Field Finset Filter
set_option maxHeartbeats 2700000
variable (A B : Channel)

def pairTerm (q : ℝ) (s : ℕ × ℕ) : Pair Bit Bit :=
  (q^s.1 * q^s.2) • (A.block s.1 s.2 ⊗ₖ B.block s.1 s.2)

def finalState (q : ℝ) : Pair Bit Bit := (1-q^2) • ∑' s, pairTerm A B q s

theorem block_norm (i j : ℕ) (a b : Bit) : ‖A.block i j a b‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  exact (single_le_sum (f:=fun p : Bit × Bit => ‖A.block i j p.1 p.2‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ (a,b))).trans (mass_le_one A i j)

theorem pair_summable {q : ℝ} (hq : 0 ≤ q) (hu : q < 1) :
    Summable (pairTerm A B q) := by
  have hs := summable_geometric_of_lt_one hq hu
  have hp : (0 : ℕ → ℝ) ≤ fun n => q^n := fun n => pow_nonneg hq n
  apply Summable.of_norm_bounded (hs.mul_of_nonneg hs hp hp)
  intro s
  rw [pairTerm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply mul_le_of_le_one_right (by positivity)
  rw [Matrix.norm_le_iff zero_le_one]
  intro a b
  rw [Matrix.kronecker_apply,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (block_norm A _ _ _ _)).trans (block_norm B _ _ _ _)

theorem square_positive (q : ℝ) (n : ℕ) :
    (∑ s ∈ range n ×ˢ range n, pairTerm A B q s).PosSemidef := by
  let f (z : Fin n × (Bit × Bit)) := ((z.1,z.2.1),(z.1,z.2.2))
  let H := (trunc A.block n ⊗ₖ trunc B.block n).submatrix f f
  let Q : Matrix (Fin n × (Bit × Bit)) (Bit × Bit) ℂ :=
    Matrix.of fun z a => if z.2 = a then (q:ℂ)^z.1.val else 0
  have hh : H.PosSemidef := ((A.cp n).kronecker (B.cp n)).submatrix f
  convert hh.conjTranspose_mul_mul_same Q using 1
  ext a b
  rw [sum_product,Matrix.mul_assoc,Matrix.sum_apply,Matrix.mul_apply,
    Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [Matrix.sum_apply,← Fin.sum_univ_eq_sum_range]
  have hQ (p : Fin n × (Bit × Bit)) :
      Qᴴ a p = if p.2 = a then (q:ℂ)^p.1.val else 0 := by
    by_cases h : p.2 = a <;> simp [Q,h]
  simp only [hQ,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [Q,H,f,Matrix.mul_apply,Fintype.sum_prod_type,mul_ite,trunc,pairTerm,
    Complex.real_smul,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem square_exhaustion :
    Tendsto (fun n => (range n ×ˢ range n : Finset (ℕ × ℕ))) atTop atTop := by
  apply tendsto_atTop.mpr
  intro t
  change ∀ᶠ n in atTop, ∀ s ∈ t, s ∈ range n ×ˢ range n
  apply (eventually_all_finset t).mpr
  intro s _
  filter_upwards [eventually_gt_atTop s.1,eventually_gt_atTop s.2] with n ha hb
  exact mem_product.mpr ⟨mem_range.mpr ha,mem_range.mpr hb⟩

theorem final_positive {q : ℝ} (hq : 0 ≤ q) (hu : q < 1) : (finalState A B q).PosSemidef := by
  have hs : Tendsto (fun t : Finset (ℕ × ℕ) => ∑ s ∈ t, pairTerm A B q s)
      atTop (𝓝 (∑' s, pairTerm A B q s)) := (pair_summable A B hq hu).hasSum
  have hh := Matrix.posSemidef_is_closed.mem_of_tendsto (hs.comp square_exhaustion)
    (Eventually.of_forall (square_positive A B q))
  exact Matrix.PosSemidef.smul hh (by nlinarith : 0 ≤ 1-q^2)

theorem final_trace {q : ℝ} (hq : 0 ≤ q) (hu : q < 1) :
    (finalState A B q).trace = 1 := by
  let T := Matrix.traceLinearMap (Bit × Bit) ℝ ℂ
  have ht := (pair_summable A B hq hu).hasSum.map T T.continuous_of_finiteDimensional
  have hs : HasSum (fun s : ℕ × ℕ => (pairTerm A B q s).trace)
      (∑' s, pairTerm A B q s).trace := ht
  have he (i j : ℕ) :
      (pairTerm A B q (i,j)).trace = if i=j then (((q^2)^i:ℝ):ℂ) else 0 := by
    rw [pairTerm,Matrix.trace_smul,Matrix.trace_kronecker,A.tp,B.tp]
    dsimp only
    split
    · subst j
      simp only [Complex.real_smul,mul_one,← pow_mul,← pow_add,two_mul]
    · simp
  have hh := Complex.hasSum_ofReal.mpr
    (hasSum_geometric_of_lt_one (sq_nonneg q) (by nlinarith : q^2 < 1))
  rw [finalState,Matrix.trace_smul,← hs.tsum_eq,hs.summable.tsum_prod]
  simp only [he,tsum_ite_eq',hh.tsum_eq,Complex.real_smul,Complex.ofReal_inv]
  exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by nlinarith : 1-q^2 ≠ 0))

end Mediation.Fock
