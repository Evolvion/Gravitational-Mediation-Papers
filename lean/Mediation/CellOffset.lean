import Mediation.CellSpline
import Mediation.CellRectangle

/-! The finite spline expectation is an average over one common offset.
This permits coupled lattice estimates at neighboring sites without
imposing a frequency cutoff or any bound on derivatives of the tests. -/

noncomputable section
namespace Mediation.Cell
open MeasureTheory Real
set_option maxHeartbeats 1500000

def site (n : ℝ) (j : ℤ) (σ : ℝ) := (knot j + σ)/n
def common (n : ℝ) (m : ℤ) (F : ℤ → ℝ) (f : ℝ → ℝ) :=
  ∫ σ, cubic σ * ∑ j ∈ indices m, F j * f (site n j σ)

theorem site_shift {n : ℤ} (hn : 0 < n) (j : ℤ) (σ : ℝ) :
    site n (j+n) σ = site n j σ + 1 := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold site knot
  push_cast
  field_simp
  ring

variable {h n M : ℝ} {m : ℤ} {F : ℤ → ℝ} {f : ℝ → ℝ}

theorem scaled_expect (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℝ) :
    expect (density h) f = expect (density (h/n^2)) (fun x => f (x/n)) := by
  have e := Measure.integral_comp_div (fun t => density h t*f t) n
  simp only [density_scaled hh hn,mul_assoc,integral_const_mul,abs_of_pos hn,smul_eq_mul] at e
  exact mul_left_cancel₀ hn.ne' e.symm

theorem common_expect (n : ℝ) (m : ℤ) (F : ℤ → ℝ) (w : Test (fun x => f (x/n)) M) :
    expect (synth (indices m) F) (fun x => f (x/n)) = common n m F f := by
  let G (j : ℤ) (x : ℝ) := cubic (x-knot j) * F j * f (x/n)
  have gi (j : ℤ) (_ : j ∈ indices m) : Integrable (G j) :=
    w.int ((cubic_int.comp_sub_right _).mul_const _)
  have eq (j : ℤ) (σ : ℝ) : G j (knot j+σ) = cubic σ * (F j * f (site n j σ)) := by
    unfold G site
    rw [add_sub_cancel_left,mul_assoc]
  calc
    _ = ∫ x, ∑ j ∈ indices m, G j x := by
      unfold expect synth G
      simp only [Finset.sum_mul]
    _ = ∑ j ∈ indices m, ∫ x, G j x := integral_finsetSum _ gi
    _ = ∑ j ∈ indices m, ∫ σ, G j (knot j + σ) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_add_left_eq_self]
    _ = ∫ σ, ∑ j ∈ indices m, G j (knot j + σ) :=
      (integral_finsetSum _ (fun j hj => (gi j hj).comp_add_left _)).symm
    _ = common n m F f := by
      unfold common
      simp only [eq,Finset.mul_sum]

theorem Weights.offset_error (w : Weights (h/n^2) m F) (hh : 0 < h) (hn : 0 < n)
    (test : Test (fun x => f (x/n)) M) :
    |expect (density h) f - common n m F f| ≤ splineError h n * M := by
  rw [scaled_expect hh hn,← common_expect n m F test]
  exact (test.difference (density_int w.range.pos) (synth_int _ _)).trans
    (mul_le_mul_of_nonneg_right w.error test.nonneg)

def response (L R E : ℝ → ℝ) (a b v t : ℝ) := a*L t+b*R t+2*√(a*b)*v*E t
def quadrature (L R E : ℝ → ℝ) (n : ℝ) (m : ℤ) (F : ℤ → ℝ) (a b v : ℝ) :=
  common n m F (response L R E a b v)

variable {L R E : ℝ → ℝ} {a b v : ℝ}

theorem response_cont (cl : Continuous L) (cr : Continuous R) (ce : Continuous E)
    (a b v : ℝ) : Continuous (response L R E a b v) := by unfold response; fun_prop

theorem Weights.quadrature_error (w : Weights (h/n^2) m F) (hh : 0 < h) (hn : 0 < n)
    (cl : Continuous L) (cr : Continuous R) (ce : Continuous E)
    (bound : ∀ t, |response L R E a b v t| ≤ M) :
    |score L R E h a b v - quadrature L R E n m F a b v| ≤ splineError h n * M := by
  have c := (response_cont cl cr ce a b v).comp (continuous_id.div_const n)
  exact w.offset_error (f:=response L R E a b v) hh hn
    ⟨c.aestronglyMeasurable,fun x => bound (x/n)⟩

theorem Tests.response_bound (t : Tests L R E M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (unit : a+b = 1) (hv : |v| ≤ 1) (x : ℝ) :
    |response L R E a b v x| ≤ 2*M := by
  have e := t.cross.bound x
  have r : |v*E x| ≤ M := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hv (abs_nonneg _)).trans (by simpa using e)
  have p := triangle_three ha hb (show 0 ≤ 2*√(a*b) by positivity)
    (t.left.bound x) (t.right.bound x) r
  rw [unit,one_mul] at p
  rw [response,mul_assoc (2*√(a*b))]
  linarith only [p,mul_le_mul_of_nonneg_right (coherence_le ha hb unit) t.left.nonneg]

end Mediation.Cell
