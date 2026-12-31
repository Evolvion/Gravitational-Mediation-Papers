import Mediation.ScalarEnergy

/-! Quadratic slack and sufficiency of the scalar lattice test. The
mixed term is controlled with its common complex coefficient after both
axes have been combined. -/

noncomputable section
namespace Mediation.Planes.ScalarTest
open scoped Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory Matrix Mediation.Field Mediation.Overlap
open Mediation.Twin Mediation.Ridge
open Mediation.Cell (site cubic indices pop splineError)
set_option maxHeartbeats 2400000

variable {ω h q v I : ℝ} {n m : ℤ} {F g : ℤ → ℝ}

theorem mixed_slack {C U B r d p G : ℝ} (hc : 0 ≤ C) (hc' : C ≤ 1) (hb : 0 < B)
    (test : r^2*d^2 ≤ U*B) (hg : G^2=C*(1-C)) (hp : |p| ≤ G*d) :
    2*r*p ≤ C*U+(1-C)*B := by
  have hn : 0 ≤ U := nonneg_of_mul_nonneg_left
    ((mul_nonneg (sq_nonneg r) (sq_nonneg d)).trans test) hb
  have c := sub_nonneg.mpr hc'
  have l : (r*p)^2 ≤ (C*U)*((1-C)*B) := by
    calc
      _ = r^2*|p|^2 := by rw [mul_pow,sq_abs]
      _ ≤ r^2*(G*d)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hp 2) (sq_nonneg _)
      _ = C*(1-C)*(r^2*d^2) := by rw [mul_pow,hg]; ring
      _ ≤ C*(1-C)*(U*B) := mul_le_mul_of_nonneg_left test (mul_nonneg hc c)
      _ = _ := by ring
  apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg hc hn) (mul_nonneg c hb.le))
  linarith only [l,sq_nonneg (C*U-(1-C)*B)]

theorem slack {C W Z κ r d o p u G : ℝ} (hc : 0 ≤ C) (hc' : C ≤ 1)
    (hr : 0 < r^2) (hb : 0 < κ-2*r^2*W)
    (test : o+d^2/(κ-2*r^2*W) ≤ (κ-Z)/r^2-W)
    (hg : G^2=C*(1-C)) (hp : |p| ≤ G*d) (hu : u ≤ C*o) :
    C*Z+r^2*(2-C)*W+r^2*u+2*r*p ≤ κ := by
  have l : d^2/(κ-2*r^2*W) ≤ (κ-Z)/r^2 - (W+o) := by linarith only [test]
  rw [div_le_iff₀ hb] at l
  have e := mul_le_mul_of_nonneg_left l hr.le
  rw [← mul_assoc,mul_sub (r^2),mul_div_cancel₀ _ hr.ne'] at e
  have a := mixed_slack hc hc' hb e hg hp
  linarith only [a,mul_le_mul_of_nonneg_left hu hr.le]

theorem energy_checked (w : ScalarTest ω h n m F g q v I) :
    Cell.EnergyChecked ω h n m F q v I := by
  intro α i j P hw
  have e := w.bound P.o.ω hw
  have live := w.live
  rw [← amplitude_sq] at e live
  apply (w.pair_energy P).trans
  exact slack (by positivity) P.orthogonal.bound live e.1 e.2 P.orthogonal.norm
    (single_bound P.o _ _ _ _ _ _) (double_bound P.o P.orthogonal _ _ _ _)

/-- The scalar corner certificate implies the signed half-CHSH margin
for arbitrary finite Bob settings and every stationary orbit above ω. -/
theorem checked (w : ScalarTest ω h n m F g q v I) : Cell.Checked ω h n m F q v I :=
  Cell.Checked.of_energy w.energy_checked

end Mediation.Planes.ScalarTest
