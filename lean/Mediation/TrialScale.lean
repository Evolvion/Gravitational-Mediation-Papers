import Mediation.OrientationInteger
import Mediation.PhysicalAxes

/-! Integer Legendre rows. A common multiple clears all denominators
in the directions used in the certificates. -/

noncomputable section
namespace Mediation.Rigid
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

structure Valid (g : Grid) : Prop where
  dpos : 0 < g.d
  range : g.a ≤ g.d
  Dpos : 0 < g.D
  gap : 2 * g.D < g.N

variable {g : Grid}

def sep (g : Grid) : ℝ := g.N / (g.D : ℝ)
def tilt (g : Grid) : ℝ := g.a / (g.d : ℝ)

theorem sep_gt (h : Valid g) : 2 < sep g := by
  apply (lt_div_iff₀ (by exact_mod_cast h.Dpos : 0 < (g.D:ℝ))).mpr
  exact_mod_cast h.gap

def angle (h : Valid g) : Tilt := ⟨tilt g, by
  unfold tilt
  rw [abs_of_nonneg (by positivity)]
  exact (div_le_one (by exact_mod_cast h.dpos : 0 < (g.d:ℝ))).mpr (by exact_mod_cast h.range)⟩

theorem spos (h : Valid g) : 0 < (S g : ℝ) := by
  have := h.dpos
  have := Nat.factorial_pos g.L
  have := Nat.factorial_pos (g.L+g.M)
  unfold S
  positivity

theorem isum_cast (f : ℕ → ℤ) (n : ℕ) :
    (isum f n : ℝ) = ∑ m ∈ Finset.range n, (f m : ℝ) := by
  induction n with
  | zero => simp [isum]
  | succ n ih => rw [isum, Int.cast_add,ih,Finset.sum_range_succ]

theorem whole_cast (h : Valid g) (l m : ℕ) :
    (whole g l m : ℝ) = (g.d:ℝ)^(2*l) * fac l * leg l m (tilt g) := by
  have hd : 0 < (g.d:ℝ) := by exact_mod_cast h.dpos
  induction l generalizing m with
  | zero => cases m <;> simp [whole,leg,fac]
  | succ l ih =>
    cases m with
    | zero =>
      rw [whole,leg,fac_succ,show 2*(l+1) = 2*l+2 by omega,pow_add]
      push_cast
      rw [ih,ih]
      unfold tilt
      field_simp
    | succ m =>
      rw [whole,leg,fac_succ,show 2*(l+1) = 2*l+2 by omega,pow_add]
      push_cast
      rw [ih,ih]
      unfold tilt
      field_simp

theorem divisible {l m : ℕ} (hl : l ≤ g.L) (hm : m ≤ g.M) :
    g.d^(2*l+m) * l.factorial * (l+m).factorial ∣ S g :=
  mul_dvd_mul (mul_dvd_mul (Nat.pow_dvd_pow _ (by omega)) (Nat.factorial_dvd_factorial hl))
    (Nat.factorial_dvd_factorial (Nat.add_le_add hl hm))

theorem Z_cast (h : Valid g) {l m : ℕ} (hl : l ≤ g.L) (hm : m ≤ g.M) :
    (Z g l m : ℝ) = (S g:ℝ) * leg l m (tilt g) / ((g.d:ℝ)^m * fac (l+m)) := by
  let k := S g / (g.d^(2*l+m) * l.factorial * (l+m).factorial)
  have he : (k:ℝ) * ((g.d:ℝ)^(2*l+m) * fac l * fac (l+m)) = S g := by
    unfold fac
    exact_mod_cast Nat.div_mul_cancel (divisible hl hm)
  have hd : 0 < (g.d:ℝ) := by exact_mod_cast h.dpos
  have hf := fac_pos (l+m)
  change (((k:ℤ) * whole g l m : ℤ) : ℝ) = _
  rw [Int.cast_mul,Int.cast_natCast,whole_cast h,← he,pow_add]
  field_simp

end Mediation.Rigid
