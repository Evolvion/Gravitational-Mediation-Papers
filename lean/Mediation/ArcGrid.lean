import Mediation.Digits
import Mediation.PhysicalAxes

/-! Spectral range and the projective parameter on each subinterval.
The abstract grid leaves the witness coefficients unrestricted. -/

noncomputable section
namespace Mediation.ArcPoly
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

def lambda : ℝ := levelN / (unit:ℝ)
def u (g : Mesh) : ℝ := g.a / (g.b : ℝ)

structure Valid (g : Mesh) : Prop where
  cut : g.p = 1 ∨ g.p = 2
  length : 1 ≤ g.L
  low : g.left < g.right
  high : g.right ≤ 5
  pos : 0 < g.a
  lt : g.a < g.b
  above : lambda < u g
  below : u g ^ 3 < lambda

variable {g : Mesh}

theorem lambda_pos : 0 < lambda := by norm_num [lambda,levelN,unit]

theorem lambda_lt : lambda < Mediation.Distance.level := by
  rw [Mediation.Distance.level, Real.lt_sqrt lambda_pos.le]
  norm_num [lambda,levelN,unit]

theorem unit_pos : (0:ℝ) < unit := by norm_num [unit]

theorem bpos (h : Valid g) : (0:ℝ) < g.b := by exact_mod_cast h.pos.trans h.lt

theorem upos (h : Valid g) : 0 < u g := lambda_pos.trans h.above

theorem ult (h : Valid g) : u g < 1 :=
  (div_lt_one (bpos h)).mpr (by exact_mod_cast h.lt)

def disk (h : Valid g) : Disk :=
  ⟨u g,by rw [abs_of_pos (upos h)];exact ult h⟩

def distance (g : Mesh) := u g + 1/u g

theorem dist_gt (h : Valid g) : 2 < distance g := spacing_gt (u := disk h) (upos h)

def den (y : ℝ) := 5 + 5*y
def num (g : Mesh) (y : ℝ) := (g.left:ℝ) + g.right*y
def cosine (g : Mesh) (y : ℝ) := num g y / den y

theorem den_pos {y : ℝ} (hy : 0 ≤ y) : 0 < den y := by unfold den; positivity

theorem between {y : ℝ} (h : Valid g) (hy : 0 ≤ y) :
    0 ≤ cosine g y ∧ cosine g y < 1 := by
  have ha : (g.left:ℝ) < g.right := by exact_mod_cast h.low
  have hb : (g.right:ℝ) ≤ 5 := by exact_mod_cast h.high
  refine ⟨div_nonneg (by unfold num; positivity) (den_pos hy).le,(div_lt_one (den_pos hy)).mpr ?_⟩
  unfold num den
  linarith only [ha,hb,mul_le_mul_of_nonneg_right hb hy]

def direction (h : Valid g) {y : ℝ} (hy : 0 ≤ y) : Tilt :=
  ⟨cosine g y,by rw [abs_of_nonneg (between h hy).1]; exact (between h hy).2.le⟩

theorem covers {x : ℝ} (hl : (g.left:ℝ) ≤ 5*x) (hr : 5*x < g.right) :
    ∃ y : ℝ, 0 ≤ y ∧ cosine g y = x := by
  let y := (5*x-(g.left:ℝ))/(g.right-5*x)
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr.le)
  refine ⟨y,hy,(div_eq_iff (den_pos hy).ne').mpr ?_⟩
  have he : y * ((g.right:ℝ)-5*x) = 5*x-g.left := div_mul_cancel₀ _ (sub_pos.mpr hr).ne'
  unfold num den
  linarith only [he]

def evaluateRow (y : ℝ) (z : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => (((z % 10^16 : ℕ) - (5*10^15 : ℤ) : ℤ) : ℝ) +
    y * evaluateRow y (z / 10^16) k

def coeff (g : Mesh) (y : ℝ) (minus : Bool) (l m : ℕ) : ℝ :=
  evaluateRow y (g.data (idx g minus l m)) g.K

theorem read_models (y : ℝ) (z k : ℕ) : Models y (read z k) (evaluateRow y z k) := by
  induction k generalizing z with
  | zero => simpa [evaluateRow,read] using constant y 0
  | succ k ih =>
    rw [read,evaluateRow]
    exact (constant _ _).add ((symbol _).mul (ih _))

theorem t_models (y : ℝ) : Models y t (den y) := by
  have h : Models y (C 5) 5 := by simpa using constant y 5
  exact h.add (h.mul (symbol y))

theorem r_models (g : Mesh) (y : ℝ) : Models y (r g) (num g y) := by
  simpa only [r,num,Int.cast_natCast] using
    (constant y g.left).add ((constant y g.right).mul (symbol y))

theorem coeff_models (g : Mesh) (y : ℝ) (minus : Bool) (l m : ℕ) :
    Models y (coef g minus l m) (coeff g y minus l m) := read_models _ _ _

theorem shared {l : ℕ} (hl : g.p ≤ l) (y : ℝ) (minus : Bool) (m : ℕ) :
    coeff g y minus l m = coeff g y false l 0 := by
  simp [coeff,idx,not_lt.mpr hl]

end Mediation.ArcPoly
