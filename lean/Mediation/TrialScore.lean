import Mediation.TrialProjection

/-! Exact norm and retained energy. No floating-point estimates of the
angle, the blocks or the projection enter these identities. -/

noncomputable section
namespace Mediation.Rigid
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

variable {g : Grid}

theorem raw_norm (g : Grid) (V : Trial) (l : ℕ) :
    ‖raw g V l‖ ^ 2 = (g.N:ℝ)^(2*l) * ((S g:ℝ) ^ 2 *
      (isum (fun m => R g l m * (take g V l m)^2) (g.M+1) : ℝ)) := by
  rw [raw,synth_squares,slots,isum_cast,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show 2*m/2 = m by omega,Int.cast_mul,Int.cast_natCast,Int.cast_pow,
    mul_pow,mul_pow,rad_sq,mul_pow,Nat.mul_comm 2 l,pow_mul]
  ring

theorem trial_norm (h : Valid g) (V : Trial) (b : Bool) {l : ℕ} (hl : l ≤ g.L) :
    ‖trial h V b l‖ ^ 2 = ‖raw g V l‖^2 - ((g.N:ℝ)^l * (remove g V b l:ℝ))^2 := by
  cases b
  · simp [trial,remove]
  · rw [trial,norm_sub_sq_real,real_inner_smul_right,exact_remove h V hl,norm_smul,
      Real.norm_eq_abs,(axisOf (angle h)).unit,mul_one,sq_abs]
    ring

theorem exact_norm (h : Valid g) (V : Trial) (b : Bool) :
    amplitude (degrees g) (trial h V b) = (size g V b : ℝ) := by
  rw [amplitude,degrees,size,isum_cast]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [trial_norm h V b (Nat.le_of_lt_succ (Finset.mem_range.mp hl)),raw_norm,
    Int.cast_mul,Int.cast_natCast,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    Int.cast_pow,Nat.cast_pow,Nat.cast_pow,Nat.mul_comm 2 l,pow_mul]
  ring

theorem scaled_component (h : Valid g) (V : Trial) (b : Bool) {l m : ℕ} (hl : l ≤ g.L)
    (hm : m ≤ g.M) :
    (g.D:ℝ)^l * (S g:ℝ) * component (trial h V b) (2*m) l =
      (g.N:ℝ)^l * fac l * Real.sqrt (W g m) * (term g V b l m : ℝ) := by
  rw [component,angular_at,show order (2*m) = m by unfold order;omega]
  by_cases hml : m ≤ l
  · have hh : (axisOf (angle h)).z l (2*m) = zonalCoeff l m (tilt g) := zonal_at _ _ _
    rw [trial,lp.coeFn_sub,Pi.sub_apply,raw_at g V l hm,lp.coeFn_smul,Pi.smul_apply,
      smul_eq_mul,hh,term,ite_eq_left hml,Int.cast_mul,Int.cast_natCast,Int.cast_sub,
      Int.cast_mul,Int.cast_natCast,Int.cast_mul,Nat.cast_pow,Nat.cast_pow,
      mul_assoc ((g.N:ℝ)^l) (fac l), ← rad_pascal g hml]
    linear_combination (g.D:ℝ)^l * (g.N:ℝ)^l * azimuth l m * (remove g V b l:ℝ) *
      rad_zonal h hl hm
  · rw [term,ite_eq_right hml,azimuth,ite_eq_right hml]
    simp

theorem scaled_entry (h : Valid g) (V U : Trial) (b : Bool) {m i j : ℕ}
    (hm : m ≤ g.M) (hi : i ≤ g.L) (hj : j ≤ g.L) :
    (g.N:ℝ) * (S g:ℝ)^2 * (pascal (sep g) i j *
      component (trial h V true) (2*m) i * component (trial h U b) (2*m) j) =
      (g.D:ℝ) * (W g m:ℝ) *
        ((term g V true i m:ℝ) * (fac (i+j) * (term g U b j m:ℝ))) := by
  have hh := congrArg₂ (· * ·) (scaled_component h V true hi hm) (scaled_component h U b hj hm)
  have he : (g.D:ℝ)^i * (g.D:ℝ)^j * (S g:ℝ)^2 * (component (trial h V true) (2*m) i *
      component (trial h U b) (2*m) j) =
      (g.N:ℝ)^i * (g.N:ℝ)^j * fac i * fac j * (W g m:ℝ) *
        ((term g V true i m:ℝ) * (term g U b j m:ℝ)) := by
    rw [← Real.sq_sqrt (Nat.cast_nonneg (W g m) : (0:ℝ) ≤ _)]
    linarith only [hh]
  have hi' := fac_pos i
  have hj' := fac_pos j
  have hp : (0:ℝ) < g.N := by exact_mod_cast (show 0 < g.N by linarith [h.gap])
  have hd : (0:ℝ) < g.D := by exact_mod_cast h.Dpos
  rw [pascal,Nat.choose_symm_add,choose_quotient,sep,div_pow,pow_succ,pow_add,pow_succ,pow_add]
  field_simp
  linear_combination (g.D:ℝ)*fac (i+j) * he

end Mediation.Rigid
