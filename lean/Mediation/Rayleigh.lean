import Mediation.FiniteRows

/-! Best constant for all finite tests, characterized exactly by the
full compressed operator. The set of admissible bounds is closed. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

open Mediation.Distance

def kappa (p : ℕ) (s : ℝ) := sInf {b : ℝ | tests p s b}

theorem pascal_pos {s : ℝ} (hs : 0 < s) (i j : ℕ) : 0 < pascal s i j := by
  have hc : 0 < (i+j).choose i := Nat.choose_pos (by omega)
  unfold pascal
  positivity

theorem single_le {p : ℕ} {s b : ℝ} (h : tests p s b) : pascal s p p ≤ b := by
  have hh : allowed p {p} (fun _ => 1) := by
    intro i hi
    simp only [Finset.mem_singleton] at hi
    omega
  simpa [energy] using h _ _ hh

theorem below (p : ℕ) (s : ℝ) : BddBelow {b : ℝ | tests p s b} :=
  ⟨pascal s p p, fun _ h => single_le h⟩

theorem spectral_bound (k : ℕ) {u : Disk} (hu : 0 ≤ u.val) (x : Modes) :
    ⟪block k u x, x⟫_ℝ ≤ u.val ^ (k+1) * ‖x‖^2 := by
  have h := (squares (transform k u x)).mul_left (u.val ^ (k+1))
  rw [LinearIsometry.norm_map] at h
  apply hasSum_le _ (form k u x x) h
  intro i
  rw [mul_assoc, ← sq, value]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (sq_nonneg _) (by linarith [disk_sq u]))) (sq_nonneg _)

theorem root_test (p : ℕ) {s : ℝ} (hs : 2 < s) : tests p s (root s) := by
  apply (tests_iff p hs _).mpr
  intro x _
  simpa only [zero_add, pow_one, radius] using
    (spectral_bound 0 (u := radius hs) (root_pos hs).le x)

theorem closed_tests (p : ℕ) (s : ℝ) : IsClosed {b : ℝ | tests p s b} := by
  simp only [tests, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.mul continuous_const)

theorem optimal (p : ℕ) {s : ℝ} (hs : 2 < s) : tests p s (kappa p s) :=
  (closed_tests p s).csInf_mem ⟨_,root_test p hs⟩ (below p s)

theorem kappa_pos (p : ℕ) {s : ℝ} (hs : 2 < s) : 0 < kappa p s :=
  (pascal_pos (by linarith : 0 < s) p p).trans_le (single_le (optimal p hs))

theorem minimal {p : ℕ} {s b : ℝ} (h : tests p s b) : kappa p s ≤ b :=
  csInf_le (below p s) h

theorem le_root (p : ℕ) {s : ℝ} (hs : 2 < s) : kappa p s ≤ root s :=
  minimal (root_test p hs)

theorem best (p : ℕ) {s : ℝ} (hs : 2 < s) (b : ℝ) :
    kappa p s ≤ b ↔ bounded p (radius hs) b := by
  rw [← tests_iff p hs b]
  refine ⟨fun h T x hx => (optimal p hs _ _ hx).trans ?_, minimal⟩
  exact mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem bound (p : ℕ) {s : ℝ} (hs : 2 < s) : bounded p (radius hs) (kappa p s) :=
  (best p hs _).mp le_rfl

theorem safe_constant {s : ℝ} (hs : 2 < s) (ht : root s ≤ 0.86) (extra : Bool) :
    kappa (deletes extra) s ≤ level ↔ safe (root s) extra :=
  (best _ hs _).trans (safe_iff (root_pos hs) ht extra (u := radius hs)).symm

end Mediation.Harmonic
