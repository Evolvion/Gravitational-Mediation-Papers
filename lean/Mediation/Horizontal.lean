import Mediation.MultipoleSplit

/-! Horizontal versus dipole. In every positive degree the projection
of the axial unit vector off a horizontal zonal is longer than the
order-one multiplier. This observation avoids optimizing a tilt. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

structure Horizontal (Z : Zonal) : Prop where
  center : Z.cosine = 0
  first : Z.z 1 0 = 0
  degrees : ∀ i j, i < order j → Z.z i j = 0

def hasHorizontal (A : Axes) := ∃ Z ∈ A.choices, Horizontal Z

theorem central_weight {Z : Zonal} (hz : Horizontal Z) (n : ℕ) :
    n = 0 ∧ Z.z n 0 = 1 ∨ ((n:ℝ)+1) * Z.z n 0^2 < 1 := by
  induction n using Nat.twoStepInduction with
  | zero => exact Or.inl ⟨rfl,Z.base⟩
  | one => right; rw [hz.first]; norm_num
  | more n ih _ =>
    right
    have h : ((n:ℝ)+1) * Z.z n 0^2 ≤ 1 := by
      rcases ih with ⟨h0,h1⟩|h
      · rw [h1,h0]; norm_num
      · exact h.le
    have he := Z.recurrence n
    rw [hz.center, mul_zero, zero_mul, zero_sub] at he
    have he' := congrArg (fun t : ℝ => t^2) he
    simp only [neg_sq,mul_pow] at he'
    push_cast
    apply lt_of_mul_lt_mul_left _ (sq_nonneg ((n:ℝ)+2))
    have h' := mul_le_mul_of_nonneg_left h
      (show 0 ≤ ((n:ℝ)+3)*(n+1) by positivity)
    have h'' := congrArg (fun t : ℝ => ((n:ℝ)+3)*t) he'
    linarith only [h',h'']

def spare (Z : Zonal) (l : ℕ) := 1 - Z.z l 0^2

theorem better_factor {Z : Zonal} (hz : Horizontal Z) {l : ℕ} (hl : 0 < l) :
    dipole l ^ 2 < spare Z l := by
  rw [dipole,dipole_factor hl,spare,div_lt_iff₀ (by positivity)]
  have h := (central_weight hz l).resolve_left (fun h => hl.ne' h.1)
  linarith only [h]

def offZonal (Z : Zonal) (l : ℕ) : Modes := e 0 - (Z.z l 0) • Z.z l

theorem offZonal_size (Z : Zonal) (l : ℕ) : ‖offZonal Z l‖^2 = spare Z l := by
  rw [offZonal,norm_sub_sq_real,e_norm,real_inner_smul_right,coordinate,norm_smul,
    Real.norm_eq_abs,Z.unit,mul_one,sq_abs,spare]
  ring

theorem offZonal_orth (Z : Zonal) (l : ℕ) : ⟪Z.z l,offZonal Z l⟫_ℝ = 0 := by
  rw [offZonal,inner_sub_right,real_inner_comm (e 0),coordinate,real_inner_smul_right,
    real_inner_self_eq_norm_sq,Z.unit]
  ring

theorem offZonal_at (Z : Zonal) (l : ℕ) : offZonal Z l 0 = spare Z l := by
  rw [← coordinate,offZonal,inner_sub_right,real_inner_self_eq_norm_sq,e_norm,
    real_inner_smul_right,coordinate,spare]
  ring

def horizontalTrial (Z : Zonal) (l : ℕ) : Modes :=
  (dipole l / spare Z l) • offZonal Z l

theorem horizontal_size {Z : Zonal} (hz : Horizontal Z) (l : ℕ) :
    ‖horizontalTrial Z l‖^2 < 1 := by
  by_cases hl : l = 0
  · subst l
    simp [horizontalTrial,dipole,azimuth]
  have hb := better_factor hz (Nat.pos_of_ne_zero hl)
  have hc := (sq_nonneg _).trans_lt hb
  rw [horizontalTrial,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,offZonal_size,div_pow]
  field_simp
  exact hb

theorem horizontal_at {Z : Zonal} (hz : Horizontal Z) (l : ℕ) :
    horizontalTrial Z l 0 = dipole l := by
  by_cases hl : l = 0
  · subst l
    simp [horizontalTrial,dipole,azimuth]
  have hc := (sq_nonneg _).trans_lt (better_factor hz (Nat.pos_of_ne_zero hl))
  rw [horizontalTrial,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,offZonal_at,div_mul_cancel₀ _ hc.ne']

theorem horizontal_support {Z : Zonal} (hz : Horizontal Z) {l j : ℕ} (hj : l < order j) :
    horizontalTrial Z l j = 0 := by
  have hn : j ≠ 0 := by unfold order at hj; omega
  rw [horizontalTrial,offZonal,lp.coeFn_smul,Pi.smul_apply,lp.coeFn_sub,Pi.sub_apply,
    lp.coeFn_smul,Pi.smul_apply,hz.degrees _ _ hj]
  simp [e,lp.single_apply,hn]

end Mediation.Harmonic
