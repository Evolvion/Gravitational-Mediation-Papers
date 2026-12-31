import Mediation.DisplacementChannel

/-! Rotating the final qubit is a change of decoder. Every output basis
therefore admits the same displaced-coordinate representation. -/

noncomputable section
namespace Mediation.Displacement
open Finset Matrix Mediation.Krylov Mediation.Field Mediation.Fock
open scoped Matrix ComplexConjugate InnerProductSpace
set_option maxHeartbeats 3200000

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {D : Readout n E}

def change (D : Readout n E) (U : BasisChange) : Readout n E :=
  fun i => ∑ j, U.valᴴ i j • D j

theorem change_apply (D : Readout n E) (U : BasisChange) (i : Bit) (x : Register n) :
    change D U i x = ∑ j, U.valᴴ i j • D j x := by
  simp only [change,LinearMap.sum_apply,LinearMap.smul_apply]

theorem change_decoder (hD : IsDecoder D) (U : BasisChange) : IsDecoder (change D U) := by
  intro x y
  simp only [change_apply,sum_inner,inner_sum,inner_smul_left,inner_smul_right,mul_sum]
  rw [← hD x y,Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  have h (j : Bit) :
      ∑ b, U.valᴴ b i * (conj (U.valᴴ b j) * ⟪D j x,D i y⟫_ℂ) =
        (if j = i then 1 else 0 : ℂ) * ⟪D j x,D i y⟫_ℂ := by
    simp only [← mul_assoc,← sum_mul]
    have he (b : Bit) : conj (U.valᴴ b j) = U.val j b := by simp
    simp_rw [he,mul_comm (U.valᴴ _ i) (U.val j _)]
    rw [← Matrix.mul_apply,unitary_right,Matrix.one_apply]
  simp_rw [h]
  simp [ite_mul]

theorem change_atoms (w : Register n) (D : Readout n E) (U : BasisChange)
    (b : Bit) (i : Idx n) :
    atoms w (change D U b) i = ∑ j, U.valᴴ b j • atoms w (D j) i := by
  rw [atoms,change_apply,Finset.smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm _ _ _

theorem change_left (a : Points n) (w : Register n) (D : Readout n E) (U : BasisChange)
    (b : Bit) (G : Register n →ₗ[ℂ] E) (k l : ℕ) :
    entry a w (change D U b) G k l = ∑ j, U.valᴴ b j * entry a w (D j) G k l := by
  simp only [entry,raw,change_atoms,inner_sum,inner_smul_right,mul_sum,← mul_div_assoc,
    ← sum_div]
  congr 1
  rw [Finset.sum_comm (s:=univ) (t:=univ) (f:=fun (j : Bit) i =>
    ∑ r, U.valᴴ b j * (overlap (a i) (a r) k l * ⟪atoms w G r,atoms w (D j) i⟫_ℂ))]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm (s:=univ) (t:=univ) (f:=fun (j : Bit) r =>
    U.valᴴ b j * (overlap (a i) (a r) k l * ⟪atoms w G r,atoms w (D j) i⟫_ℂ))]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem change_right (a : Points n) (w : Register n) (D : Readout n E) (U : BasisChange)
    (b : Bit) (G : Register n →ₗ[ℂ] E) (k l : ℕ) :
    entry a w G (change D U b) k l = ∑ j, U.val j b * entry a w G (D j) k l := by
  have he (j : Bit) : conj (U.valᴴ b j) = U.val j b := by simp
  simp only [entry,raw,change_atoms,sum_inner,inner_smul_left,he,mul_sum,← mul_div_assoc,
    ← sum_div]
  congr 1
  rw [Finset.sum_comm (s:=univ) (t:=univ) (f:=fun (j : Bit) i =>
    ∑ r, U.val j b * (overlap (a i) (a r) k l * ⟪atoms w (D j) r,atoms w G i⟫_ℂ))]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm (s:=univ) (t:=univ) (f:=fun (j : Bit) r =>
    U.val j b * (overlap (a i) (a r) k l * ⟪atoms w (D j) r,atoms w G i⟫_ℂ))]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem turn_channel (a : Points n) (w : Register n) (hw : ‖w‖ = 1)
    (hD : IsDecoder D) (U : BasisChange) :
    turn (channel a w hw D hD) U = channel a w hw (change D U) (change_decoder hD U) := by
  apply (Channel.mk.injEq _ _ _ _ _ _).mpr
  funext k l
  ext i j
  change (U.valᴴ * block a w D k l * U.val) i j =
    entry a w (change D U i) (change D U j) k l
  rw [Matrix.mul_apply,change_right]
  apply sum_congr rfl
  intro t _
  rw [mul_comm _ (U.val t j),Matrix.mul_apply,change_left]
  rfl

theorem controlled (a : Points n) (w : Register n) (hw : ‖w‖ = 1)
    (hD : IsDecoder D) : Controlled n (channel a w hw D hD) := by
  intro U
  rw [turn_channel]
  let G := change D U
  refine ⟨E,inferInstance,inferInstance,a,weights a w,G 1,
    fun c => (weights_bound a w c).trans_eq hw,decoder_bound (change_decoder hD U) 1,?_,?_⟩
  · intro c k
    exact prob_sum a w c (G 1) k
  · intro s k
    refine ⟨(entry a (mask s w) (G 1) (G 1) k k).re,fun c => ?_⟩
    rw [← weights_mask]
    exact prob_sum _ _ _ _ _

end Mediation.Displacement
