import Mediation.ArcBound

/-! Allowed Lagrange multipliers. Degrees below the cutoff can be used
freely. Above the cutoff they must be multiples of the forbidden axis,
with the same coefficient for both signs of the mixed test. -/

noncomputable section
namespace Mediation.ArcPoly
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

variable {g : Mesh} {T : Finset ℕ} {X Y : Pattern} {y : ℝ}

def lowMode (g : Mesh) (y : ℝ) (b : Bool) (l : ℕ) :=
  coeff g y b l 0 • e 0 +
    (if l = 1 then Real.sqrt (1-cosine g y^2) * coeff g y b l 1 else 0) • e 2

def forbidden (g : Mesh) (y : ℝ) (b : Bool) : Pattern := fun l =>
  if l < g.p then lowMode g y b l else coeff g y b l 0 • zonalVector l (cosine g y)

theorem low_at (g : Mesh) (y : ℝ) (b : Bool) (l n : ℕ) :
    lowMode g y b l n = (if n = 0 then coeff g y b l 0 else 0) +
      (if n = 2 ∧ l = 1 then Real.sqrt (1-cosine g y^2)*coeff g y b l 1 else 0) := by
  rw [← coordinate,lowMode,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,coordinate,coordinate]
  by_cases hn : n = 2 <;> simp [e,lp.single_apply,Pi.single_apply,hn,eq_comm]

theorem forbidden_graded (g : Mesh) (y : ℝ) (b : Bool) (T : Finset ℕ) :
    graded T (forbidden g y b) := by
  intro l _ n hn
  rw [forbidden]
  split
  · rw [low_at]
    unfold order at hn
    simp [show n ≠ 0 by omega,show ¬(n = 2 ∧ l = 1) by omega]
  rw [← coordinate,real_inner_smul_right,coordinate,zonal_degree _ _ _ hn,mul_zero]

theorem forbidden_even (g : Mesh) (y : ℝ) (b : Bool) (T : Finset ℕ) :
    evenSlots T (forbidden g y b) := by
  intro l _ n hn
  rw [forbidden]
  split
  · rw [low_at]
    simp [show n ≠ 0 by omega,show n ≠ 2 by omega]
  have hi : n ∉ cosineSlots l := by
    intro ht
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp ht
    omega
  rw [← coordinate,real_inner_smul_right,coordinate,zonalVector,synth_at,ite_eq_right hi,mul_zero]

def P (g : Mesh) (y : ℝ) (l m : ℕ) :=
  if l < g.p then 1 else leg l m (cosine g y)

def eps (m : ℕ) : ℝ := if m = 0 then 1 else 2

theorem forbidden_at (h : Valid g) (y : ℝ) (b : Bool) {l m : ℕ} (hm : m ≤ l) :
    forbidden g y b l (2*m) =
      Real.sqrt (eps m * ratio l m * (1-cosine g y^2)^m) * P g y l m * coeff g y b l m := by
  rw [forbidden,P]
  split
  · rename_i hl
    rw [low_at]
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp [eps,ratio_zero]
    have := h.cut
    have hl1 : l = 1 := by omega
    have hm1 : m = 1 := by omega
    subst l m
    norm_num [eps,ratio,fac,Nat.factorial]
  · rename_i hl
    rw [← coordinate,real_inner_smul_right,coordinate,zonal_at,shared (not_lt.mp hl) y b m,
      shared (not_lt.mp hl) y b 0,mul_comm (coeff g y false l 0)]
    rfl

theorem cancel_pair (h : Valid g) (hy : 0 ≤ y) (hx : admissible g.p T X)
    (hy' : admissible g.p T Y) (hz : orthogonal T X (axisOf (direction h hy)))
    (hs : g.mixed = false → X = Y) (U : Finset ℕ) :
    pair T U (X+Y) (forbidden g y false) +
      pair T U (X-Y) (if g.mixed then forbidden g y true else 0) = 0 := by
  rw [pair,pair,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro l hl
  have ht := (Finset.mem_inter.mp hl).1
  by_cases hp : l < g.p
  · simp [hx.1 l ht hp,hy'.1 l ht hp]
  have ha : ⟪X l,zonalVector l (cosine g y)⟫_ℝ = 0 := (real_inner_comm _ _).trans (hz l ht)
  cases hm : g.mixed with
  | false =>
    rw [← hs hm]
    simp [forbidden,hp,inner_add_left,real_inner_smul_right,ha]
  | true =>
    simp [forbidden,hp,inner_add_left,inner_sub_left,real_inner_smul_right,
      shared (not_lt.mp hp) y true 0,ha]

end Mediation.ArcPoly
