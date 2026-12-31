import Mediation.KrylovLaw
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Vandermonde

/-! The weighted Vandermonde family gives an orthonormal Krylov basis
for distinct coordinates and nonzero weights. -/

noncomputable section
namespace Mediation.Krylov
open Matrix Finset InnerProductSpace Module
open scoped Matrix ComplexConjugate InnerProductSpace
set_option maxHeartbeats 2600000

abbrev Register (n : ℕ) := EuclideanSpace ℂ (Idx n)
abbrev Points (n : ℕ) := Idx n → ℂ

variable {n : ℕ} {a : Points n} {v : Register n}

def columns (a : Points n) (v : Register n) (j : Idx n) : Register n :=
  WithLp.toLp 2 fun i => a i ^ j.val * v i

theorem columns_zero (a : Points n) (v : Register n) : columns a v 0 = v := by
  ext i
  simp [columns]

def coord (a : Points n) : Register n →ₗ[ℂ] Register n where
  toFun w := WithLp.toLp 2 fun i => a i * w i
  map_add' u w := by ext i; simp [mul_add]
  map_smul' c w := by ext i; simp [mul_left_comm]

theorem coord_columns (a : Points n) (v : Register n) (i j : Idx n)
    (h : i.val + 1 = j.val) :
    coord a (columns a v i) = columns a v j := by
  ext b
  simp [columns,coord,← h,pow_succ',mul_assoc]

theorem cyclic (ha : Function.Injective a) (hv : ∀ i, v i ≠ 0) :
    LinearIndependent ℂ (columns a v) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h i
  suffices g = 0 by rw [this]; rfl
  apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero ha
  intro j
  have hh := congrArg (fun w : Register n => w j) h
  simp only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,columns,
    smul_eq_mul,← mul_assoc,← sum_mul,PiLp.zero_apply] at hh
  exact (mul_eq_zero.mp hh).resolve_right (hv j)

def basis (a : Points n) (v : Register n) : OrthonormalBasis (Idx n) ℂ (Register n) :=
  gramSchmidtOrthonormalBasis finrank_euclideanSpace (columns a v)

def frame (a : Points n) (v : Register n) : Op n :=
  Matrix.of fun i j => basis a v j i

def reduced (a : Points n) (U : Op n) := Uᴴ * (diagonal a * U)

structure Adapted (a : Points n) (v : Register n) (U : Op n) : Prop where
  unit : Uᴴ * U = 1
  first : ∀ i, (‖v‖:ℂ) * U i 0 = v i
  shape : ∀ i j, j.val+1 < i.val → reduced a U i j = 0

theorem frame_unit (a : Points n) (v : Register n) :
    (frame a v)ᴴ * frame a v = 1 := by
  ext i j
  have h := orthonormal_iff_ite.mp (basis a v).orthonormal i j
  simpa only [frame,mul_apply,conjTranspose_apply,of_apply,Complex.star_def,Matrix.one_apply,
    PiLp.inner_apply,RCLike.inner_apply'] using h

theorem reduced_apply (a : Points n) (v : Register n) (i j : Idx n) :
    reduced a (frame a v) i j = ⟪basis a v i,coord a (basis a v j)⟫_ℂ := by
  rw [reduced,mul_apply]
  simp only [conjTranspose_apply,diagonal_mul,frame,of_apply,Complex.star_def,
    PiLp.inner_apply,RCLike.inner_apply',coord,LinearMap.coe_mk,AddHom.coe_mk]

variable (ha : Function.Injective a) (hv : ∀ i, v i ≠ 0)
include ha hv

theorem basis_eq (j : Idx n) :
    basis a v j = gramSchmidtNormed ℂ (columns a v) j :=
  gramSchmidtOrthonormalBasis_apply _
    ((gramSchmidtNormed_orthonormal (cyclic ha hv)).ne_zero j)

theorem frame_first (i : Idx n) : (‖v‖:ℂ) * frame a v i 0 = v i := by
  have hz : v ≠ 0 := by intro h; exact hv 0 (by rw [h]; rfl)
  have he : gramSchmidt ℂ (columns a v) 0 = v :=
    (gramSchmidt_bot ℂ (columns a v)).trans (columns_zero a v)
  rw [frame,of_apply,basis_eq ha hv,gramSchmidtNormed,he,PiLp.smul_apply,smul_eq_mul]
  simp [hz]

theorem frame_shape (i j : Idx n) (h : j.val+1 < i.val) :
    reduced a (frame a v) i j = 0 := by
  rw [reduced_apply]
  have hs : basis a v j ∈ Submodule.span ℂ (columns a v '' Set.Iic j) := by
    rw [basis_eq ha hv,gramSchmidtNormed]
    exact Submodule.smul_mem _ _ (gramSchmidt_mem_span ℂ _ le_rfl)
  generalize basis a v j = w at hs ⊢
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,hl,rfl⟩ := hx
    have hh : l.val ≤ j.val := hl
    let m : Idx n := ⟨l.val+1,by omega⟩
    rw [coord_columns a v l m rfl]
    exact gramSchmidtOrthonormalBasis_inv_triangular _ _
      (show m < i by change l.val+1 < i.val; omega)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,inner_add_right,hx,hy,zero_add]
  | smul c x _ hx => rw [map_smul,inner_smul_right,hx,mul_zero]

theorem frame_adapted : Adapted a v (frame a v) :=
  ⟨frame_unit a v,frame_first ha hv,frame_shape ha hv⟩

end Mediation.Krylov
