import Mediation.CellCubic

/-! Local four-knot representation of a finite cardinal cubic spline.
The corrected Taylor polynomials reproduce the value at the evaluation
point exactly, even at a cell boundary. -/

noncomputable section
namespace Mediation.Cell
open MeasureTheory Real Set
set_option maxHeartbeats 1800000

def knot (j : ℤ) := (j:ℝ)+1/2

theorem knot_next (j : ℤ) : knot (j+1) = knot j + 1 := by unfold knot; push_cast; ring
theorem knot_prev (j : ℤ) : knot (j-1) = knot j - 1 := by unfold knot; push_cast; ring
theorem knot_two (j : ℤ) : knot (j+2) = knot j + 2 := by unfold knot; push_cast; ring
theorem knot_mono : Monotone knot := by
  intro i j h
  unfold knot
  exact add_le_add_left (by exact_mod_cast h) _

def synth (s : Finset ℤ) (F : ℤ → ℝ) (x : ℝ) := ∑ j ∈ s, cubic (x-knot j)*F j

theorem synth_cont (s : Finset ℤ) (F : ℤ → ℝ) : Continuous (synth s F) := by
  unfold synth
  exact continuous_finsetSum _ (fun j _ =>
    (cubic_cont.comp (continuous_id.sub continuous_const)).mul continuous_const)

theorem synth_int (s : Finset ℤ) (F : ℤ → ℝ) : Integrable (synth s F) := by
  unfold synth
  exact integrable_finsetSum _ (fun j _ => (cubic_int.comp_sub_right _).mul_const _)

def halo (a b : ℤ) := Finset.Ico (a-1) (b+2)
def exactWeight (d : ℝ) (j : ℤ) := corrected d (knot j)
def exactSpline (d : ℝ) (a b : ℤ) := synth (halo a b) (exactWeight d)

theorem four_indices (k : ℤ) :
    Finset.Ico (k-1) (k+3) = {k-1,k,k+1,k+2} := by
  ext j
  simp only [Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem synth_local {a b k : ℤ} (ha : a ≤ k) (hb : k < b)
    {x : ℝ} (hx : x ∈ Icc (knot k) (knot (k+1))) (F : ℤ → ℝ) :
    synth (halo a b) F x =
      cubic (x-knot k+1)*F (k-1) + cubic (x-knot k)*F k +
      cubic (x-knot k-1)*F (k+1) + cubic (x-knot k-2)*F (k+2) := by
  have sub : Finset.Ico (k-1) (k+3) ⊆ halo a b := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [halo,Finset.mem_Ico]
    omega
  have zero : ∀ j ∈ halo a b, j ∉ Finset.Ico (k-1) (k+3) → cubic (x-knot j)*F j = 0 := by
    intro j _ hj
    rw [Finset.mem_Ico] at hj
    have e : 2 ≤ |x-knot j| := by
      by_cases h : j < k-1
      · have p := knot_mono (show j+2 ≤ k by omega)
        rw [knot_two] at p
        linarith only [p,hx.1,le_abs_self (x-knot j)]
      · have p := knot_mono (show k+1+2 ≤ j by omega)
        rw [knot_two] at p
        linarith only [p,hx.2,neg_le_abs (x-knot j)]
    rw [cubic_zero e,zero_mul]
  rw [synth,← Finset.sum_subset sub zero,four_indices]
  rw [Finset.sum_insert (by simp; omega),Finset.sum_insert (by simp),
    Finset.sum_insert (by simp),Finset.sum_singleton,knot_prev,knot_next,knot_two,
    show x-(knot k-1)=x-knot k+1 by ring, show x-(knot k+1)=x-knot k-1 by ring,
    show x-(knot k+2)=x-knot k-2 by ring]
  ring

theorem reproduce {x u t : ℝ} (d : ℝ) (h : u ∈ Icc (0:ℝ) 1) (e : t = x-u) :
    cubic (u+1)*expansion d (t-1) x + cubic u*expansion d t x +
      cubic (u-1)*expansion d (t+1) x + cubic (u-2)*expansion d (t+2) x = density d x := by
  rw [e,cubic_left h,cubic_first h,cubic_second h,cubic_right h]
  unfold expansion peano
  ring

end Mediation.Cell
