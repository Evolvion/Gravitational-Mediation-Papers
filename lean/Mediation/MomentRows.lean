import Mediation.Pascal
import Mediation.Distance

/-! Transforming the two constraints, with their full square-summable
domains. The first derivative row is obtained from its geometric
generating series; no interchange of an infinite sum and a derivative. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

open Mediation.Distance

def momentRow (u : Disk) : Modes :=
  u.val^2 • transform 0 u (e 0) - u.val • transform 0 u (e 1)

def factor (u : Disk) : ℝ := Real.sqrt (1-u.val^2) * (1-u.val^2)

theorem factor_pos (u : Disk) : 0 < factor u :=
  mul_pos (Real.sqrt_pos.mpr (disk_sq u)) (disk_sq u)

theorem basis_pair (u t : Disk) (i : ℕ) :
    ⟪kernel 0 t, transform 0 u (e i)⟫_ℝ = prefactor u t * (swap u t).val ^ i := by
  rw [← self_dual, action, real_inner_smul_left, real_inner_comm, coordinate,
    kernel_apply, weight_zero, one_mul, zero_add, pow_one]

theorem row_eval (u t : Disk) :
    ⟪kernel 0 t, momentRow u⟫_ℝ = factor u * (t.val*u.val/(1-t.val*u.val)^2) := by
  rw [momentRow, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    basis_pair, basis_pair, pow_zero, pow_one]
  simp only [factor, prefactor, swap, mul_comm t.val u.val]
  have h := denom u t
  field_simp
  ring

theorem row_coord (u : Disk) (n : ℕ) :
    momentRow u n = factor u * ((n:ℝ) * u.val^n) := by
  suffices (fun i => momentRow u i) = fun i : ℕ => factor u * ((i:ℝ)*u.val^i) from
    congrFun this n
  apply coefficients
  intro t
  have he := evaluate 0 (momentRow u) t
  simp only [weight_zero, one_mul, row_eval] at he
  refine ⟨_, he, ?_⟩
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := t.val*u.val)
    (by rw [Real.norm_eq_abs]; exact mul_lt t u)
  apply (h.mul_left (factor u)).congr_fun
  intro j
  rw [mul_pow]
  ring

theorem row_inner (u : Disk) (x : Modes) :
    ⟪momentRow u, x⟫_ℝ =
      u.val^2 * transform 0 u x 0 - u.val * transform 0 u x 1 := by
  rw [momentRow, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    self_dual, self_dual, coordinate, coordinate]

theorem mass_row (u : Disk) :
    transform 0 u (e 0) = Real.sqrt (1-u.val^2) • kernel 0 u := by
  have hzero : (0 : ℝ) ∈ {t : ℝ | |t| < 1} := by simp
  let z : Disk := ⟨0,hzero⟩
  have hz : e 0 = kernel 0 z := by
    apply lp.ext
    funext j
    cases j with
    | zero => simp [kernel_apply, e, lp.single_apply]
    | succ j => simp [kernel_apply, e, lp.single_apply, z]
  have h : swap u z = u := by
    apply Subtype.ext
    simp [swap,z]
  rw [hz, action, h]
  simp [prefactor,z]

theorem mass_iff (u : Disk) (x : Modes) :
    transform 0 u x 0 = 0 ↔
      HasSum (fun i => vector u.val i * x (i+1)) (-x 0) := by
  have h := dot (kernel 0 u) x
  simp only [kernel_apply, weight_zero, one_mul] at h
  have h' := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.sum_range_one, pow_zero, one_mul] at h'
  rw [← coordinate, ← self_dual, mass_row, real_inner_smul_left,
    mul_eq_zero, or_iff_right (Real.sqrt_pos.mpr (disk_sq u)).ne']
  constructor
  · intro hm
    rw [hm, zero_sub] at h'
    exact h'
  · intro hs
    linarith only [h'.unique hs]

theorem moment_iff {u : Disk} (hu : 0 < u.val) (x : Modes) (hm : transform 0 u x 0 = 0) :
    transform 0 u x 1 = 0 ↔
      HasSum (fun i => moment u.val i * x (i+1)) 0 := by
  have h : HasSum (fun i : ℕ => ((i:ℝ)*u.val^i)*x i)
      (⟪momentRow u, x⟫_ℝ / factor u) := by
    apply ((dot (momentRow u) x).div_const _).congr_fun
    intro i
    rw [row_coord]
    have := factor_pos u
    field_simp
  have h' := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_add,
    Nat.cast_one, row_inner, hm, mul_zero] at h'
  constructor
  · intro hv
    rw [hv, mul_zero, sub_self, zero_div] at h'
    exact h'
  · intro hs
    have e' := h'.unique hs
    have hz := (div_eq_zero_iff.mp e').resolve_right (factor_pos u).ne'
    exact (mul_eq_zero.mp (show u.val * transform 0 u x 1 = 0 by linarith only [hz])).resolve_left hu.ne'

end Mediation.Harmonic
