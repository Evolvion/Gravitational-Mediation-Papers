import Mediation.TrialScore

/-! A projected trial on the left, with either the identical trial
or a free partner on the right. Unscored orders have nonnegative
energy in the first case and exactly zero pairing in the second. -/

noncomputable section
namespace Mediation.Rigid
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

variable {g : Grid}

def sectorValue (s : ℝ) (T : Finset ℕ) (X Y : Pattern) (n : ℕ) :=
  ∑ i ∈ T, ∑ j ∈ T, pascal s i j * component X n i * component Y n j

theorem sectorSum (s : ℝ) (T : Finset ℕ) (X Y : Pattern) :
    HasSum (sectorValue s T X Y) (interaction s T X Y) := by
  let f (i j n : ℕ) := pascal s i j * component X n i * component Y n j
  have hh (i j : ℕ) : HasSum (f i j)
      (pascal s i j * ⟪angular i (X i),angular j (Y j)⟫_ℝ) := by
    refine ((dot _ _).mul_left _).congr_fun fun n => ?_
    simp only [f,component,mul_assoc]
  have hh' (i : ℕ) := hasSum_sum (s := T) (f := f i) fun j _ => hh i j
  exact hasSum_sum (s := T) (f := fun i n => ∑ j ∈ T, f i j n) fun i _ => hh' i

theorem kept_le (h : Valid g) (V U : Trial) {b : Bool} (he : b = true → U = V) :
    ∑ n ∈ cosineSlots g.M, sectorValue (sep g) (degrees g) (trial h V true) (trial h U b) n ≤
      interaction (sep g) (degrees g) (trial h V true) (trial h U b) := by
  apply sum_le_hasSum _ _ (sectorSum _ _ _ _)
  intro n hn
  cases b
  · have hh (j : ℕ) : component (trial h U false) n j = 0 := by
      rw [component,angular_at,trial]
      simp only [remove,Bool.false_eq_true,ite_false,Int.cast_zero,mul_zero,zero_smul,sub_zero]
      rw [raw,synth_at,ite_eq_right hn,mul_zero]
    simp [sectorValue,hh]
  · rw [he rfl]
    change 0 ≤ energy (sep g) (degrees g) (component (trial h V true) n)
    rw [← pairing_eq (sep_gt h)]
    exact nonnegative _ (root_pos (sep_gt h)).le _

theorem product_le (h : Valid g) (V U : Trial) {b : Bool} (he : b = true → U = V) :
    (g.D:ℝ) * (product g V U b:ℝ) ≤
      (g.N:ℝ) * (S g : ℝ)^2 * interaction (sep g) (degrees g) (trial h V true) (trial h U b) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (kept_le h V U he) (by positivity))
  apply le_of_eq
  rw [slots,product,isum_cast]
  simp only [sectorValue,degrees,Int.cast_mul,Int.cast_natCast,isum_cast,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun i hi =>
    Finset.sum_congr rfl fun j hj => ?_
  rw [scaled_entry h V U b (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  unfold fac
  ring

theorem rational_margin (h : Valid g) (V U : Trial) {b : Bool} (he : b = true → U = V)
    (ht : accepts g V U b) :
    0.707106782 * (amplitude (degrees g) (trial h V true) + amplitude (degrees g) (trial h U b)) <
      2 * interaction (sep g) (degrees g) (trial h V true) (trial h U b) := by
  have hi : ((707106782*g.N*(S g)^2 : ℕ):ℝ) * ((size g V true:ℝ) + (size g U b:ℝ)) <
      ((2*10^9*g.D : ℕ):ℝ) * (product g V U b:ℝ) := by
    unfold accepts at ht
    exact_mod_cast ht
  push_cast at hi
  have hp : (0:ℝ) < g.N := by exact_mod_cast (show 0 < g.N by linarith [h.gap])
  rw [exact_norm,exact_norm]
  apply lt_of_mul_lt_mul_left _ (mul_nonneg hp.le (sq_nonneg (S g:ℝ)))
  linarith only [hi,product_le h V U he]

theorem verified_lower (h : Valid g) (V U : Trial) {b : Bool} (he : b = true → U = V)
    (ht : accepts g V U b) :
    Mediation.Distance.level < correlation axes g.p true b (sep g) := by
  have hs := sep_gt h
  have h0 := rational_margin h V U he ht
  have h1 := (le_abs_self _).trans (homogeneous hs (trial_eligible h V true) (trial_eligible h U b))
  have h2 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      Real.sqrt x * Real.sqrt y ≤ (x+y)/2 := by
    linarith only [sq_nonneg (Real.sqrt x - Real.sqrt y),Real.sq_sqrt hx,Real.sq_sqrt hy]
  have h3 := h1.trans (mul_le_mul_of_nonneg_left (h2 _ _ (amp_nonneg _ _) (amp_nonneg _ _))
    (correlation_nonneg _ _ _ _ hs))
  have h4 : Mediation.Distance.level < 0.707106782 := by
    rw [Mediation.Distance.level, Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  apply lt_trans h4
  apply lt_of_mul_lt_mul_right _ (add_nonneg (amp_nonneg (degrees g) (trial h V true))
    (amp_nonneg (degrees g) (trial h U b)))
  linarith only [h0,h3]

end Mediation.Rigid
