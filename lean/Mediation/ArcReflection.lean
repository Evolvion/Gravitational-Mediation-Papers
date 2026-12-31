import Mediation.ArcBound

/-! Reflection across the equator is the same diagonal isometry on
both arrays. The extra degree sign cancels from each zero condition. -/

noncomputable section
namespace Mediation.ArcPoly
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

variable {p : ℕ} {T : Finset ℕ} {X Y : Pattern}

theorem leg_negative (l m : ℕ) (x : ℝ) :
    leg l m (-x) = (-1:ℝ)^l * (-1:ℝ)^m * leg l m x := by
  induction l generalizing m with
  | zero => cases m <;> simp [leg]
  | succ l ih =>
    cases m with
    | zero =>
      rw [leg,leg,ih 0,ih 1,pow_succ]
      ring
    | succ m =>
      rw [leg,leg,ih m,ih (m+1),pow_succ,pow_succ]
      ring

def signs (n : ℕ) : ℝ := (-1:ℝ)^(order n)

theorem signs_le : Contracts signs := by intro n; simp [signs,abs_pow]

def mirrored (X : Pattern) : Pattern := fun l => damp signs_le (X l)

theorem mirrored_adm (hx : admissible p T X) : admissible p T (mirrored X) := by
  refine ⟨fun i hi hl => by simp [mirrored,hx.1 i hi hl],
    fun i hi n hn => by simp [mirrored,hx.2.1 i hi n hn],?_⟩
  apply le_trans _ hx.2.2
  exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (damp_norm _ _) _)

theorem mirrored_score (s : ℝ) (T : Finset ℕ) (X Y : Pattern) :
    interaction s T (mirrored X) (mirrored Y) = interaction s T X Y := by
  unfold interaction
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  apply (dot _ _).unique
  apply (dot _ _).congr_fun
  intro n
  have he : signs n * signs n = 1 := by rw [signs,← mul_pow];simp
  simp only [angular_at,mirrored,damp_at]
  linear_combination azimuth i (order n)*X i n*azimuth j (order n)*Y j n * he

theorem mirrored_axis (l : ℕ) (x : ℝ) :
    damp signs_le (zonalVector l (-x)) = (-1:ℝ)^l • zonalVector l x := by
  apply lp.ext
  funext n
  rw [damp_at,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hn : n % 2 = 0
  · obtain ⟨m,rfl⟩ : ∃ m, n = 2*m := ⟨n/2, by omega⟩
    rw [signs,order_even,zonal_at,zonal_at,zonalCoeff,zonalCoeff,leg_negative,neg_sq]
    have he : (-1:ℝ)^m * (-1:ℝ)^m = 1 := by rw [← mul_pow];simp
    linear_combination (-1:ℝ)^l * Real.sqrt ((if m = 0 then 1 else 2) *
      ratio l m * (1-x^2)^m) * leg l m x * he
  have ht : n ∉ cosineSlots l := by
    intro ht
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp ht
    omega
  simp [zonalVector,synth_at,ht]

def mirror (c : Tilt) : Tilt := ⟨-c.val,by simpa using c.property⟩

theorem mirrored_orth {c : Tilt} (hz : orthogonal T X (axisOf c)) :
    orthogonal T (mirrored X) (axisOf (mirror c)) := by
  intro l hl
  change ⟪zonalVector l (-c.val),damp signs_le (X l)⟫_ℝ = 0
  rw [damp_inner,mirrored_axis,real_inner_smul_left]
  exact mul_eq_zero_of_right _ (hz l hl)

end Mediation.ArcPoly
