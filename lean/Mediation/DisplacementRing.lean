import Mediation.DisplacementFloor
import Mediation.Polygon

/-! A normalized uniform control on a regular polygon. The decoder sends
the negative first character to the excited output, preserving coherence
with the constant character and resetting all other components. -/

noncomputable section
namespace Mediation.Displacement
open Finset Mediation.Krylov Mediation.Field Mediation.Fock ZMod AddChar
open scoped ComplexConjugate InnerProductSpace
set_option maxHeartbeats 2600000

variable {n : ℕ}

def phase (k : ℕ) : Points (k+2) := fun i => stdAddChar (ZMod.finEquiv (k+3) i)

theorem phase_norm (k : ℕ) (i : Idx (k+2)) : ‖phase k i‖ = 1 := by
  simp [phase,stdAddChar_apply]

theorem phase_sum (k j : ℕ) (hj : j < k+2) : ∑ i, phase k i ^ (j+1) = 0 := by
  have hn : ((j+1:ℕ) : ZMod (k+3)) ≠ 0 := by
    intro h
    have hh := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at hh
    omega
  have he (i : Idx (k+2)) :
      phase k i ^ (j+1) = stdAddChar (((j+1:ℕ) : ZMod (k+3)) * ZMod.finEquiv (k+3) i) := by
    rw [phase,← map_nsmul_eq_pow,nsmul_eq_mul]
  simp_rw [he]
  apply (Equiv.sum_comp (ZMod.finEquiv (k+3)).toEquiv
    (fun z => stdAddChar (((j+1:ℕ):ZMod (k+3))*z))).trans
  exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar (k+3) hn)

def flat (n : ℕ) : Register n := WithLp.toLp 2 fun _ => 1

def uniform (n : ℕ) : Register n := (‖flat n‖:ℂ)⁻¹ • flat n

theorem uniform_norm (n : ℕ) : ‖uniform n‖ = 1 := by
  apply norm_smul_inv_norm
  intro h
  have he := congrArg (fun w : Register n => w 0) h
  simp [flat] at he

def character (k p h : ℕ) : Register (k+2) := label (phase k) (uniform (k+2)) p h

theorem character_zero (k : ℕ) : character k 0 0 = uniform (k+2) := by
  ext i
  simp [character,label]

theorem character_norm (k p h : ℕ) : ‖character k p h‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  have he := PiLp.norm_sq_eq_of_L2 _ (uniform (k+2))
  rw [uniform_norm] at he
  rw [PiLp.norm_sq_eq_of_L2,he]
  simp [character,label,phase_norm]

theorem character_miss (k j : ℕ) (hj : j < k+2) :
    ⟪character k 1 0,character k 0 j⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  have he (i : Idx (k+2)) : ⟪character k 1 0 i,character k 0 j i⟫_ℂ =
      phase k i ^ (j+1) * (conj ((‖flat (k+2)‖:ℂ)⁻¹) * (‖flat (k+2)‖:ℂ)⁻¹) := by
    simp only [character,label,uniform,PiLp.smul_apply,flat,smul_eq_mul,RCLike.inner_apply',
      map_mul,starRingEnd_self_apply,pow_zero,mul_one,one_mul,pow_succ]
    ring
  simp_rw [he]
  rw [← sum_mul,phase_sum k j hj,zero_mul]

def resetMap (u v : Register n) : Readout n (Register n) :=
  fun i => if i = 1 then
    { toFun := fun x => ⟪v,x⟫_ℂ • u
      map_add' := fun x y => by rw [inner_add_right,add_smul]
      map_smul' := fun c x => by rw [inner_smul_right,mul_smul,RingHom.id_apply] }
  else
    { toFun := fun x => x - ⟪v,x⟫_ℂ • v
      map_add' := fun x y => by rw [inner_add_right,add_smul]; abel
      map_smul' := fun c x => by rw [inner_smul_right,mul_smul,RingHom.id_apply,smul_sub] }

theorem reset_zero (u v x : Register n) :
    resetMap u v 0 x = x - ⟪v,x⟫_ℂ • v := by simp [resetMap]

theorem reset_one (u v x : Register n) : resetMap u v 1 x = ⟪v,x⟫_ℂ • u := by simp [resetMap]

theorem inner_unit {x : Register n} (hx : ‖x‖ = 1) : ⟪x,x⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K,hx]
  simp

theorem reset_decoder {u v : Register n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    IsDecoder (resetMap u v) := by
  intro x y
  rw [Fin.sum_univ_two,reset_zero,reset_zero,reset_one,reset_one]
  simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    inner_unit hu,inner_unit hv,inner_conj_symm]
  ring

def ringReadout (k : ℕ) := resetMap (uniform (k+2)) (character k 1 0)

theorem ring_decoder (k : ℕ) : IsDecoder (ringReadout k) :=
  reset_decoder (uniform_norm _) (character_norm _ _ _)

def locations (k : ℕ) (x : ℝ) : Points (k+2) :=
  fun i => (Real.sqrt x : ℂ) * phase k i

def ringChannel (k : ℕ) (x : ℝ) :=
  channel (locations k x) (uniform (k+2)) (uniform_norm _) (ringReadout k) (ring_decoder k)

theorem ring_implemented (k : ℕ) (x : ℝ) : Implemented (k+2) (ringChannel k x) :=
  ⟨Register (k+2),inferInstance,inferInstance,locations k x,uniform (k+2),uniform_norm _,
    ringReadout k,ring_decoder k,rfl⟩

end Mediation.Displacement
