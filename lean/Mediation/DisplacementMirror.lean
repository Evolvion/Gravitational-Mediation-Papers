import Mediation.DisplacementUpper

/-! A conjugate experiment is implemented by conjugating the finite
register, locations and decoder. Pairing these two experiments makes all
the off-diagonal squeezed-state contractions nonnegative. -/

noncomputable section
namespace Mediation.Displacement
open Finset Mediation.Krylov Mediation.Field Mediation.Fock
open scoped Matrix ComplexConjugate InnerProductSpace
set_option maxHeartbeats 2600000

variable {n : ℕ}

def reflect (x : Register n) : Register n := WithLp.toLp 2 fun i => conj (x i)

theorem reflect_add (x y : Register n) : reflect (x+y) = reflect x + reflect y := by
  ext i
  simp [reflect]

theorem reflect_smul (c : ℂ) (x : Register n) : reflect (c • x) = conj c • reflect x := by
  ext i
  simp [reflect]

theorem reflect_twice (x : Register n) : reflect (reflect x) = x := by
  ext i
  simp [reflect]

theorem reflect_norm (x : Register n) : ‖reflect x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [PiLp.norm_sq_eq_of_L2,reflect]

theorem reflect_inner (x y : Register n) :
    ⟪reflect x,reflect y⟫_ℂ = conj ⟪x,y⟫_ℂ := by
  simp [PiLp.inner_apply,reflect]

def mirror (D : Readout n (Register n)) : Readout n (Register n) :=
  fun i => {
    toFun := fun x => reflect (D i (reflect x))
    map_add' := fun x y => by rw [reflect_add,map_add,reflect_add]
    map_smul' := fun c x => by
      rw [reflect_smul,map_smul,reflect_smul,starRingEnd_self_apply,RingHom.id_apply] }

theorem mirror_decoder {D : Readout n (Register n)} (h : IsDecoder D) : IsDecoder (mirror D) := by
  intro x y
  simp only [mirror,LinearMap.coe_mk,AddHom.coe_mk,reflect_inner,← map_sum,h _ _,
    starRingEnd_self_apply]

theorem mirror_atoms (w : Register n) (D : Readout n (Register n)) (b : Bit) (i : Idx n) :
    atoms (reflect w) (mirror D b) i = reflect (atoms w (D b) i) := by
  have he : reflect (EuclideanSpace.single i 1) = EuclideanSpace.single i 1 := by
    ext j
    simp [reflect,EuclideanSpace.single,PiLp.single_apply]
  rw [atoms,atoms,reflect_smul]
  change conj (w i) • reflect (D b (reflect _)) = _
  rw [he]

theorem mirror_kernel (k l : ℕ) (z : ℂ) : kernel k l (conj z) = conj (kernel k l z) := by
  induction k generalizing l with
  | zero => simp [kernel]
  | succ k ih => simp [kernel,ih]

theorem mirror_overlap (a b : ℂ) (k l : ℕ) :
    overlap (conj a) (conj b) k l = conj (overlap a b k l) := by
  rw [overlap,overlap,map_mul,← map_sub,mirror_kernel]
  simp [gaussian,← Complex.exp_conj,map_ofNat]

theorem mirror_entry (a : Points n) (w : Register n) (D : Readout n (Register n))
    (i j : Bit) (k l : ℕ) :
    entry (star a) (reflect w) (mirror D i) (mirror D j) k l =
      conj (entry a w (D i) (D j) k l) := by
  simp only [entry,raw,Pi.star_apply,Complex.star_def,mirror_overlap,mirror_atoms,
    reflect_inner,map_div₀,map_sum,map_mul,root_star]

def Conjugates (A B : Channel) : Prop :=
  ∀ k l i j, B.block k l i j = conj (A.block k l i j)

theorem exists_partner (a : Points n) (w : Register n) (hw : ‖w‖ = 1)
    {D : Readout n (Register n)} (h : IsDecoder D) :
    ∃ B, Implemented n B ∧ Conjugates (channel a w hw D h) B := by
  let hb := (reflect_norm w).trans hw
  refine ⟨channel (star a) (reflect w) hb (mirror D) (mirror_decoder h),
    ⟨Register n,inferInstance,inferInstance,star a,reflect w,hb,mirror D,mirror_decoder h,rfl⟩,
    fun k l i j => ?_⟩
  exact mirror_entry a w D i j k l

end Mediation.Displacement
