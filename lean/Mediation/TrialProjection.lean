import Mediation.TrialWeights

/-! Lift the integers into the full harmonic space. The subtraction
is the exact projection in the whole degree, not just in retained orders. -/

noncomputable section
namespace Mediation.Rigid
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

variable {g : Grid}

def raw (g : Grid) (V : Trial) (l : ℕ) : Modes :=
  synth (cosineSlots g.M) (fun j =>
    (g.N:ℝ)^l * (S g : ℝ) * rad g l (j/2) * (take g V l (j/2) : ℝ))

def trial (h : Valid g) (V : Trial) (b : Bool) : Pattern := fun l =>
  raw g V l - ((g.N:ℝ)^l * (remove g V b l:ℝ)) • (axisOf (angle h)).z l

def degrees (g : Grid) := Finset.range (g.L+1)

theorem slots (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ cosineSlots n, f i = ∑ m ∈ Finset.range (n+1), f (2*m) := by
  rw [cosineSlots, Finset.sum_image]
  intro i _ j _ he
  change 2*i = 2*j at he
  omega

theorem raw_at (g : Grid) (V : Trial) (l : ℕ) {m : ℕ} (hm : m ≤ g.M) :
    raw g V l (2*m) = (g.N:ℝ)^l * (S g : ℝ) * rad g l m * (take g V l m : ℝ) := by
  have hi : 2*m ∈ cosineSlots g.M :=
    Finset.mem_image.mpr ⟨m,Finset.mem_range.mpr (by omega),rfl⟩
  rw [raw,synth_at,ite_eq_left hi,show 2*m/2 = m by omega]

theorem raw_low (g : Grid) (V : Trial) {l : ℕ} (hl : l < g.p) : raw g V l = 0 := by
  simp [raw,synth,take,not_le.mpr hl]

theorem raw_high (g : Grid) (V : Trial) {l j : ℕ} (hj : l < order j) : raw g V l j = 0 := by
  by_cases hh : j ∈ cosineSlots g.M
  · obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hh
    have := Finset.mem_range.mp hm
    have hl : ¬ m ≤ l := by unfold order at hj; omega
    rw [raw_at _ _ _ (by omega)]
    simp [take,hl]
  · rw [raw,synth_at,ite_eq_right hh]

theorem exact_remove (h : Valid g) (V : Trial) {l : ℕ} (hl : l ≤ g.L) :
    ⟪raw g V l,(axisOf (angle h)).z l⟫_ℝ = (g.N:ℝ)^l * (remove g V true l : ℝ) := by
  rw [raw,synth,sum_inner,slots,remove,ite_eq_left rfl,isum_cast,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h0 := rad_zonal h hl (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
  rw [real_inner_smul_left,coordinate,show 2*m/2 = m by omega]
  change _ * zonalVector l (tilt g) (2*m) = _
  rw [zonal_at,Int.cast_mul,Int.cast_mul,Int.cast_natCast,← rad_sq]
  linear_combination - (g.N:ℝ)^l * rad g l m * (take g V l m:ℝ) * h0

theorem trial_orth (h : Valid g) (V : Trial) :
    orthogonal (degrees g) (trial h V true) (axisOf (angle h)) := by
  intro l hl
  have h0 := exact_remove h V (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
  rw [trial,inner_sub_right,real_inner_comm (raw g V l),h0,real_inner_smul_right,
    real_inner_self_eq_norm_sq,(axisOf (angle h)).unit]
  ring

theorem trial_eligible (h : Valid g) (V : Trial) (b : Bool) :
    eligible axes g.p b (degrees g) (trial h V b) := by
  constructor
  · intro l hl hp
    have hh : (g.N:ℝ)^l * (remove g V b l:ℝ) = 0 := by
      cases b
      · simp [remove]
      · rw [← exact_remove h V (Nat.le_of_lt_succ (Finset.mem_range.mp hl)),
          raw_low g V hp,inner_zero_left]
    rw [trial,raw_low _ _ hp,hh,zero_smul,sub_zero]
  · intro l _ j hj
    rw [trial,lp.coeFn_sub,Pi.sub_apply,raw_high g V hj,lp.coeFn_smul,Pi.smul_apply]
    have he : (axisOf (angle h)).z l j = 0 := zonal_degree _ _ _ hj
    rw [he,smul_zero,sub_zero]
  · rintro rfl
    exact ⟨axisOf (angle h),⟨angle h,rfl⟩,trial_orth h V⟩

end Mediation.Rigid
