import Mediation.DisplacementOutput

/-! A controlled displacement with an arbitrary isometric decoder.
The infinite discarded-mode sum gives a completely positive channel on
every finite number truncation. No branch or output is postselected. -/

noncomputable section
namespace Mediation.Displacement
open Finset Filter Matrix Mediation.Krylov Mediation.Field Mediation.Fock
open scoped Matrix ComplexConjugate InnerProductSpace ComplexOrder Topology
set_option maxHeartbeats 3200000

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Readout (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  Bit → Register n →ₗ[ℂ] E

def IsDecoder (D : Readout n E) : Prop :=
  ∀ x y, ∑ b, ⟪D b x,D b y⟫_ℂ = ⟪x,y⟫_ℂ

def block (a : Points n) (w : Register n) (D : Readout n E) (k l : ℕ) : Sq Bit :=
  Matrix.of fun b c => entry a w (D b) (D c) k l

def truncatedGram (a : Points n) (w : Register n) (D : Readout n E) (m h : ℕ) :
    Pair (Fin m) Bit :=
  (Matrix.gram ℂ (fun p : Fin m × Bit => output a w 0 (D p.2) p.1.val h))ᵀ

theorem block_cp (a : Points n) (w : Register n) (D : Readout n E) (m : ℕ) :
    (trunc (block a w D) m).PosSemidef := by
  have ht : Tendsto (fun s : Finset ℕ => ∑ h ∈ s, truncatedGram a w D m h) atTop
      (𝓝 (trunc (block a w D) m)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simp only [Matrix.sum_apply]
    exact entry_sum a w 0 (D i.2) (D j.2) i.1.val j.1.val
  apply Matrix.posSemidef_is_closed.mem_of_tendsto ht
  apply Eventually.of_forall
  intro s
  exact Matrix.posSemidef_sum s (fun h _ => (Matrix.posSemidef_gram ℂ
    (fun p : Fin m × Bit => output a w 0 (D p.2) p.1.val h)).transpose)

variable {D : Readout n E} (hD : IsDecoder D)

include hD

theorem decoder_bound (b : Bit) (x : Register n) : ‖D b x‖ ≤ ‖x‖ := by
  have hh := hD x x
  simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    ← Complex.ofReal_sum,Complex.ofReal_inj] at hh
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← hh]
  exact single_le_sum (f:=fun i => ‖D i x‖^2) (fun _ _ => by positivity) (mem_univ _)

theorem atoms_sum (w : Register n) (i j : Idx n) :
    ∑ b, ⟪atoms w (D b) j,atoms w (D b) i⟫_ℂ =
      if i = j then ((‖w i‖^2:ℝ):ℂ) else (0:ℂ) := by
  simp only [atoms,inner_smul_left,inner_smul_right,← mul_sum,hD _ _,
    EuclideanSpace.inner_single_left,map_one,one_mul,EuclideanSpace.single,
    PiLp.single_apply]
  by_cases h : i = j
  · subst j
    simp [mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp [h,Ne.symm h]

theorem raw_trace (a : Points n) {w : Register n} (hw : ‖w‖ = 1) (k l : ℕ) :
    ∑ b, raw a w (D b) (D b) k l = if k = l then (k.factorial:ℂ) else 0 := by
  unfold raw
  rw [Finset.sum_comm]
  have he (i : Idx n) :
      (∑ b, ∑ j, overlap (a i) (a j) k l * ⟪atoms w (D b) j,atoms w (D b) i⟫_ℂ) =
      (if k = l then (k.factorial:ℂ) else 0) * (‖w i‖^2:ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [← mul_sum,atoms_sum hD,mul_ite,mul_zero]
    rw [sum_ite_eq,ite_eq_left (mem_univ _),overlap_self]
  simp_rw [he]
  rw [← mul_sum,← Complex.ofReal_sum,← PiLp.norm_sq_eq_of_L2,hw]
  simp

theorem block_tp (a : Points n) {w : Register n} (hw : ‖w‖ = 1) (k l : ℕ) :
    (block a w D k l).trace = if k = l then 1 else 0 := by
  simp only [block,Matrix.trace,Matrix.diag_apply,of_apply,entry,← sum_div,
    raw_trace hD a hw k l]
  split
  next h =>
    subst l
    rw [root_sq,div_self (by exact_mod_cast (Nat.factorial_pos k).ne')]
  exact zero_div _

omit hD in
def channel (a : Points n) (w : Register n) (hw : ‖w‖ = 1)
    (D : Readout n E) (hD : IsDecoder D) : Channel where
  block := block a w D
  cp := block_cp a w D
  tp := block_tp hD a hw

end Mediation.Displacement
