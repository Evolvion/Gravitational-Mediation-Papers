import Mediation.Sector

/-! Identify the entries of the conjugated operator by uniqueness of the
power series of each row. This is the matrix in Paper I in the original
degree coordinates, before any moment or orientation restrictions. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

def spacing (u : Disk) : ℝ := u.val + 1/u.val

theorem spacing_gt {u : Disk} (hu : 0 < u.val) : 2 < spacing u := by
  have h := (abs_lt.mp u.property).2
  unfold spacing
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ hu]
  nlinarith [sq_pos_of_pos (sub_pos.mpr h)]

def shrink (u t : Disk) : Disk :=
  ⟨u.val^2 * t.val, by
    rw [abs_mul, abs_pow]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) u.property.le)).trans_lt
      t.property⟩

theorem shrink_kernel (k : ℕ) (u t : Disk) :
    eigen k u (kernel k t) = u.val^(k+1) • kernel k (shrink u t) := by
  apply lp.ext
  funext n
  change value k u n * kernel k t n = u.val ^ (k+1) * kernel k (shrink u t) n
  simp only [kernel_apply, value, shrink, mul_pow]
  ring

theorem swapped_shrink {u : Disk} (hu : 0 < u.val) (t : Disk) :
    (swap u (shrink u (swap u t))).val = 1/(spacing u - t.val) := by
  have hs : 0 < spacing u - t.val := by linarith [spacing_gt hu, (abs_lt.mp t.property).2]
  have h := denom u (shrink u (swap u t))
  apply (div_eq_div_iff h.ne' hs.ne').mpr
  have ht := denom u t
  simp only [shrink, swap, spacing]
  field_simp
  ring

theorem scalar_shrink {u : Disk} (hu : 0 < u.val) (t : Disk) :
    prefactor u t * u.val * prefactor u (shrink u (swap u t)) =
      1/(spacing u - t.val) := by
  rw [← swapped_shrink hu]
  have h := denom u (shrink u (swap u t))
  unfold prefactor
  rw [← mul_div_assoc, div_eq_iff h.ne']
  change _ = (u.val - (shrink u (swap u t)).val) / (1 - u.val * (shrink u (swap u t)).val) * _
  rw [div_mul_cancel₀ _ h.ne']
  have ht := denom u t
  simp only [shrink, swap]
  field_simp
  rw [prefactor_square]
  ring

theorem generating (k : ℕ) {u : Disk} (hu : 0 < u.val) (t : Disk) (i : ℕ) :
    block k u (kernel k t) i = weight k i / (spacing u - t.val)^(i+k+1) := by
  rw [block_apply, action, map_smul, shrink_kernel, map_smul, map_smul, action,
    smul_smul, smul_smul, ← mul_pow, ← mul_pow, scalar_shrink hu]
  change (1 / (spacing u - t.val)) ^ (k+1) * kernel k (swap u (shrink u (swap u t))) i = _
  rw [kernel_apply, swapped_shrink hu, show i+k+1 = i+(k+1) by omega,
    pow_add (spacing u - t.val) i]
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow, one_mul]
  ring

def entry (k : ℕ) (s : ℝ) (i j : ℕ) : ℝ :=
  weight k i * ((j+(i+k)).choose (i+k) : ℝ) / (s ^ (i+k+1+j) * weight k j)

theorem row_series (k : ℕ) {s : ℝ} (hs : 2 < s) (t : Disk) (i : ℕ) :
    HasSum (fun j => t.val ^ j * (weight k j * entry k s i j))
      (weight k i / (s-t.val)^(i+k+1)) := by
  have hp : 0 < s := by linarith
  have hr : ‖t.val/s‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_lt_one hp]
    linarith [t.property]
  have hz : 0 < s-t.val := by linarith [(abs_lt.mp t.property).2]
  have q : 1 - t.val / s = (s-t.val)/s := by field_simp
  have H := (hasSum_choose_mul_geometric_of_norm_lt_one (i+k) hr).mul_left
    (weight k i / s^(i+k+1))
  rw [q, div_pow, one_div, inv_div,
    show weight k i / s^(i+k+1) * (s^(i+k+1) / (s-t.val)^(i+k+1)) =
      weight k i / (s-t.val)^(i+k+1) by field_simp] at H
  refine H.congr_fun ?_
  intro j
  rw [entry, pow_add s (i+k+1), div_pow]
  have hw := weight_pos k j
  field_simp

theorem entries (k : ℕ) {u : Disk} (hu : 0 < u.val) (i j : ℕ) :
    block k u (e i) j = entry k (spacing u) i j := by
  have hc : (fun n => weight k n * block k u (e i) n) =
      fun n => weight k n * entry k (spacing u) i n := by
    apply coefficients
    intro t
    refine ⟨_, ?_, row_series k (spacing_gt hu) t i⟩
    have H := evaluate k (block k u (e i)) t
    rw [← symmetric, real_inner_comm, coordinate, generating k hu] at H
    exact H
  exact mul_left_cancel₀ (weight_pos k j).ne' (congrFun hc j)

def pascal (s : ℝ) (i j : ℕ) : ℝ :=
  ((i+j).choose i : ℝ) / s^(i+j+1)

theorem axial {u : Disk} (hu : 0 < u.val) (i j : ℕ) :
    block 0 u (e i) j = pascal (spacing u) i j := by
  rw [entries _ hu, entry, pascal, weight_zero, weight_zero, one_mul, mul_one, Nat.add_zero,
    Nat.add_comm j i, show i+1+j=i+j+1 by omega]

end Mediation.Harmonic
