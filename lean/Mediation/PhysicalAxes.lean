import Mediation.LegendreNorm
import Mediation.StrictOrientations

/-! The exact cosine-sector coefficients from Paper I, including all
tilts and both endpoints. Even coordinate 2m is the cosine of order m,
with the odd coordinates reserved for the corresponding sine modes. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

abbrev Tilt := {x : ℝ // |x| ≤ 1}

def zonalCoeff (n m : ℕ) (x : ℝ) :=
  Real.sqrt ((if m = 0 then 1 else 2) * ratio n m * (1-x^2)^m) * leg n m x

@[simp] theorem zonal_zero (n : ℕ) (x : ℝ) : zonalCoeff n 0 x = leg n 0 x := by
  simp [zonalCoeff,ratio_zero]

theorem zonal_sq (n m : ℕ) (c : Tilt) :
    zonalCoeff n (m+1) c.val ^ 2 = 2 * share n (m+1) c.val := by
  have hc : 0 ≤ 1-c.val^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) c.property 2
    rw [sq_abs,one_pow] at hh
    linarith
  have hp := ratio_pos n (m+1)
  simp only [zonalCoeff,Nat.succ_ne_zero,ite_false,mul_pow,share]
  rw [Real.sq_sqrt (by positivity)]
  ring

def cosineSlots (n : ℕ) := (Finset.range (n+1)).image (fun i => 2*i)

def zonalVector (n : ℕ) (x : ℝ) := synth (cosineSlots n) (fun j => zonalCoeff n (j/2) x)

theorem zonal_at (n m : ℕ) (x : ℝ) :
    zonalVector n x (2*m) = zonalCoeff n m x := by
  rw [zonalVector,synth_at]
  by_cases h : m ≤ n
  · have hi : 2*m ∈ cosineSlots n :=
      Finset.mem_image.mpr ⟨m,Finset.mem_range.mpr (by omega),rfl⟩
    rw [ite_eq_left hi,show 2*m/2 = m by omega]
  · have hi : 2*m ∉ cosineSlots n := by
      intro hh
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hh
      have := Finset.mem_range.mp hi
      omega
    rw [ite_eq_right hi,zonalCoeff,leg_tail n m x (by omega),mul_zero]

theorem zonal_degree (n j : ℕ) (x : ℝ) (hj : n < order j) : zonalVector n x j = 0 := by
  have ht : j ∉ cosineSlots n := by
    intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have := Finset.mem_range.mp hi
    unfold order at hj
    omega
  rw [zonalVector,synth_at,ite_eq_right ht]

theorem zonal_unit (n : ℕ) (c : Tilt) : ‖zonalVector n c.val‖ = 1 := by
  have hh : ‖zonalVector n c.val‖ ^ 2 = 1 := by
    rw [zonalVector,synth_squares,cosineSlots,Finset.sum_image]
    · simp only [show ∀ m : ℕ, 2*m/2 = m from fun m => by omega]
      rw [Finset.sum_range_succ',zonal_zero,add_comm]
      simp only [zonal_sq]
      exact addition_norm _ _
    · intro i _ j _ he
      change 2*i = 2*j at he
      omega
  nlinarith [norm_nonneg (zonalVector n c.val)]

theorem zonal_leading (n : ℕ) (x : ℝ) : zonalVector n x 0 = leg n 0 x :=
  (zonal_at n 0 x).trans (zonal_zero _ _)

def axisOf (c : Tilt) : Zonal where
  z := fun n => zonalVector n c.val
  cosine := c.val
  inRange := c.property
  unit := fun n => zonal_unit n c
  base := by rw [zonal_leading]; rfl
  recurrence := fun n => by simp only [zonal_leading]; exact legendre_recurrence _ _

def horizontal : Tilt := ⟨0,by norm_num⟩
def pole : Tilt := ⟨1,by norm_num⟩

theorem pole_vector (n : ℕ) : zonalVector n pole.val = e 0 := by
  have hh := norm_sub_sq_real (e 0) (zonalVector n pole.val)
  rw [e_norm,coordinate,zonal_leading,zonal_unit,show pole.val = (1:ℝ) from rfl,leg_pole] at hh
  change zonalVector n 1 = e 0
  apply Eq.symm
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [hh])))

theorem pole_axis : axisOf pole = vertical := by
  unfold vertical axisOf
  congr 1
  exact funext pole_vector

def axes : Axes := ⟨Set.range axisOf,⟨pole,pole_axis⟩⟩

theorem equator : hasHorizontal axes := by
  refine ⟨axisOf horizontal,⟨horizontal,rfl⟩,rfl,?_,?_⟩
  · change zonalVector 1 0 0 = 0
    rw [zonal_leading]
    norm_num [leg]
  · exact fun i j h => zonal_degree i j 0 h

def k22 (p : ℕ) := correlation axes p true true
def k23 (p : ℕ) := correlation axes p true false
def k33 (p : ℕ) := correlation axes p false false

/-- All separations. The hypotheses on generic zonals have now
been discharged for the normalized Legendre formula in the paper. -/
theorem strict_hierarchy {p : ℕ} (hp : 0 < p) {s : ℝ} (hs : 2 < s) :
    k22 p s < k23 p s ∧ k23 p s < k33 p s ∧ k33 p s = kappa p s :=
  strict_orientations equator hp hs

theorem all_targets {p : ℕ} (hp : 0 < p) {v : ℝ} (hv : 0 < v) (hv' : v < 1) :
    ∃ c22 c23 c33,
      orientationTransition axes p true true v c22 ∧
      orientationTransition axes p true false v c23 ∧
      orientationTransition axes p false false v c33 ∧
      transition p v c33 ∧ c22 < c23 ∧ c23 < c33 :=
  strict_crossings equator hp hv hv'

end Mediation.Harmonic
