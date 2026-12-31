import Mediation.TripleBudget

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Rational comparison margins are conservative after translating
all matrix entries to the real-valued test. -/

namespace TripleNat.Batch
open Mediation.Cell (pop indices splineError)

variable {p : Batch} {q v : ℝ}

def SpectrumOK (p : Batch) (q : ℝ) :=
  ∀ ν : ℝ, (p.ω:ℝ) ≤ ν →
    ‖spectrum p.n (centers p.n) (MatrixTest.O p.realU q p.realE) (2*ν)‖^2 ≤ (p.limit:ℝ)


namespace Input
variable (i : p.Input q v) (hv : p.OK = true)
include i hv

theorem τ (hη : p.η < 1) (hc : 0 < p.number TripleOut.C₁) (hb : 0 < p.B) :
    (p.τ:ℝ) ≤ MatrixTest.τ p.n p.realU q p.realE p.η := by
  rw [Batch.τ,MatrixTest.τ]
  push_cast
  apply sub_le_sub le_rfl
  have hc' : 0 < (p.number TripleOut.C₁:ℝ) := by exact_mod_cast hc
  have hb' : 0 < (p.B:ℝ) := by exact_mod_cast hb
  exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ D_positive (i.D hv) 2)
    (mul_pos hc' hb') (mul_le_mul (i.C₁ hv) (i.B hv hη) hb'.le (hc'.le.trans (i.C₁ hv)))

theorem limit (hη : p.η < 1) (hc : 0 < p.number TripleOut.C₁)
    (hd : 0 < p.number TripleOut.C₂) (ha : 0 < p.A) (hb : 0 < p.B) (ht : 0 < p.τ) :
    (p.limit:ℝ) ≤ 4*MatrixTest.A p.n p.m p.realF p.realU q p.realE p.h p.I*
      MatrixTest.C₂ p.n p.realU q*MatrixTest.τ p.n p.realU q p.realE p.η := by
  have ht' : 0 ≤ (p.τ:ℝ) := by exact_mod_cast ht.le
  have hd' : 0 ≤ (p.number TripleOut.C₂:ℝ) := by exact_mod_cast hd.le
  have ha' : 0 ≤ (p.A:ℝ) := by exact_mod_cast ha.le
  have hm := mul_le_mul_of_nonneg_left (i.A hv) (by norm_num : (0:ℝ) ≤ 4)
  have hm' := (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) ha').trans hm
  rw [Batch.limit]
  push_cast
  exact mul_le_mul (mul_le_mul hm (i.C₂ hv) hd' hm') (i.τ hv hη hc hb) ht'
    (mul_nonneg hm' (hd'.trans (i.C₂ hv)))

omit hv in
theorem test (h : p.verify = true) (hs : SpectrumOK p q) :
    MatrixTest p.ω p.h p.n p.m p.realF p.realU q v p.I p.realE p.η := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hok,hη,hη',hc,hd,ha,hb,ht⟩,_⟩ := h
  refine ⟨i.step,?_,?_,?_,?_,i.positive,?_,i.lower,i.upper,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    rw [realF,i.off j hj,Nat.cast_zero,zero_div]
  · intro j hj
    rw [realU,i.cut j hj,empty_realize _ _ _ i.scale]
  · exact fun j hj => (i.entry hok j hj).active
  · intro j
    simp only [realU,realize,realF,← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast i.cover j) (by positivity)
  · exact div_pos (by exact_mod_cast i.live) (by exact_mod_cast i.scale)
  · exact_mod_cast And.intro hη hη'
  · exact lt_of_lt_of_le (by exact_mod_cast hc) (i.C₁ hok)
  · exact lt_of_lt_of_le (by exact_mod_cast hd) (i.C₂ hok)
  · exact lt_of_lt_of_le (by exact_mod_cast ha) (i.A hok)
  · exact lt_of_lt_of_le (by exact_mod_cast hb) (i.B hok hη')
  · exact lt_of_lt_of_le (by exact_mod_cast ht) (i.τ hok hη' hc hb)
  exact fun ν hν => (hs ν hν).trans (i.limit hok hη' hc hd ha hb ht)
end Input

end TripleNat.Batch

end Mediation.Planes
