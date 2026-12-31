import Mediation.ArcGrid

/-! Generating series for the exact rows of the isometric change of basis.
Removing the square-root factors leaves a rational recurrence. -/

noncomputable section
namespace Mediation.ArcPoly
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

variable {g : Mesh}

def q (h : Valid g) (k n l : ℕ) :=
  Harmonic.weight k l * transform k (disk h) (e n) l /
    (Harmonic.weight k n * Real.sqrt (1-u g^2)^(k+1))

theorem sqrt_pos (h : Valid g) : 0 < Real.sqrt (1-u g^2) :=
  Real.sqrt_pos.mpr (disk_sq (disk h))

theorem transformed (h : Valid g) (k n l : ℕ) :
    transform k (disk h) (e n) l =
      Harmonic.weight k n / Harmonic.weight k l * Real.sqrt (1-u g^2)^(k+1) * q h k n l := by
  have := sqrt_pos h
  have := weight_pos k n
  have := weight_pos k l
  unfold q
  field_simp

theorem q_series (h : Valid g) (k n : ℕ) (t : Disk) :
    HasSum (fun l => t.val ^ l * q h k n l)
      ((swap (disk h) t).val ^ n / (1-u g*t.val)^(k+1)) := by
  have a := (evaluate k (transform k (disk h) (e n)) t).div_const
    (Harmonic.weight k n * Real.sqrt (1-u g^2)^(k+1))
  rw [← self_dual,action,real_inner_smul_left,real_inner_comm,coordinate,kernel_apply] at a
  have he : prefactor (disk h) t ^ (k+1) *
      (Harmonic.weight k n * (swap (disk h) t).val ^ n) /
      (Harmonic.weight k n * Real.sqrt (1-u g^2)^(k+1)) =
      (swap (disk h) t).val ^ n / (1-u g*t.val)^(k+1) := by
    have := sqrt_pos h
    have := weight_pos k n
    have hd : 0 < 1-u g*t.val := denom (disk h) t
    rw [prefactor,show (disk h).val = u g by rfl,div_pow]
    field_simp
  rw [he] at a
  exact a.congr_fun (fun i => by simp only [q,mul_div_assoc])

theorem q_base (h : Valid g) (k l : ℕ) :
    q h k 0 l = ((l+k).choose k : ℝ) * u g ^ l := by
  suffices q h k 0 = fun i => ((i+k).choose k : ℝ) * u g ^ i from congrFun this l
  apply coefficients
  intro t
  refine ⟨_,q_series h k 0 t,?_⟩
  rw [pow_zero]
  refine (hasSum_choose_mul_geometric_of_norm_lt_one k
    (show ‖u g * t.val‖ < 1 by rw [Real.norm_eq_abs]; exact mul_lt (disk h) t)).congr_fun ?_
  intro i
  rw [mul_pow]
  ring

def pad (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => a i

theorem pad_series {a : ℕ → ℝ} {x s : ℝ} (h : HasSum (fun i => x^i * a i) s) :
    HasSum (fun i => x^i * pad a i) (x*s) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,pad,mul_zero,sub_zero]
  exact (h.mul_left x).congr_fun (fun i => by rw [pow_succ];ring)

theorem q_rec (h : Valid g) (k n l : ℕ) :
    q h k (n+1) l - u g * pad (q h k (n+1)) l =
      u g * q h k n l - pad (q h k n) l := by
  suffices (fun l => q h k (n+1) l - u g * pad (q h k (n+1)) l) =
      fun l => u g * q h k n l - pad (q h k n) l from congrFun this l
  apply coefficients
  intro t
  let z := swap (disk h) t
  let D := 1-u g*t.val
  have hD : 0 < D := denom (disk h) t
  have h1 := q_series h k (n+1) t
  have h2 := q_series h k n t
  refine ⟨z.val^(n+1)/D^(k+1) - u g * (t.val*(z.val^(n+1)/D^(k+1))),
    (h1.sub ((pad_series h1).mul_left (u g))).congr_fun (fun _ => by ring),?_⟩
  have he : z.val^(n+1)/D^(k+1) - u g * (t.val*(z.val^(n+1)/D^(k+1))) =
      u g * (z.val^n/D^(k+1)) - t.val*(z.val^n/D^(k+1)) := by
    rw [pow_succ]
    have hz : z.val * D = u g - t.val := div_mul_cancel₀ _ hD.ne'
    field_simp
    unfold D at *
    linear_combination z.val ^ n * hz
  rw [he]
  exact ((h2.mul_left (u g)).sub (pad_series h2)).congr_fun fun _ => by ring

end Mediation.ArcPoly
