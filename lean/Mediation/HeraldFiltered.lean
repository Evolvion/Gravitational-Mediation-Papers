import Mediation.HeraldCore

/-! Explicit product-vector decompositions of the three separable
Bell edges. Every determinant-one product filter preserves their zero
cost and the cost of the residual singlet. -/

noncomputable section
namespace Mediation.Herald
open Matrix Set
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

theorem pair_add (F G : Local) (ρ σ : Native) :
    localPair F G (ρ+σ) = localPair F G ρ + localPair F G σ := by
  simp only [localPair,conjugate,mul_add,add_mul]

theorem parallelogram (A B : Local) :
    (1/2:ℝ) • (projector (A+B) + projector (A-B)) = projector A + projector B := by
  ext i j
  simp only [projector_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Complex.real_smul,map_add,map_sub]
  push_cast
  ring

variable {F G : Local} {s x y z f : ℝ}

theorem filtered_pure (hf : F.det = 1) (hg : G.det = 1) (A : Local) :
    Ensemble (localPair F G (projector A)) (cost A) := by
  rw [projector_filter,← cost_filter hf hg A]
  exact Ensemble.pure _

theorem Matched.separable {A : Local} (h : Matched A) (hf : F.det = 1) (hg : G.det = 1) :
    Ensemble (localPair F G (projector sing + projector A)) 0 := by
  have t := ((filtered_pure hf hg (sing+A)).add
    (filtered_pure hf hg (sing-A))).smul (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [h.2.1,h.2.2,add_zero,mul_zero,← pair_add,← pair_scale,parallelogram] at t
  exact t

theorem core_split (e : x+y+z = 1-s) : core s x y z =
    (s/2) • projector sing +
    (x/4) • (projector sing + projector tripX) +
    (y/4) • (projector sing + projector tripY) +
    (z/4) • (projector sing + projector tripZ) := by
  have h : (1+s)/4 = s/2+x/4+y/4+z/4 := by linarith
  rw [core,h]
  module

theorem core_ensemble (hf : F.det = 1) (hg : G.det = 1) (hs : 0 ≤ s)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (e : x+y+z = 1-s) :
    Ensemble (localPair F G (core s x y z)) s := by
  have a := (filtered_pure hf hg sing).smul (show 0 ≤ s/2 by positivity)
  have b := (matched_X.separable hf hg).smul (show 0 ≤ x/4 by positivity)
  have c := (matched_Y.separable hf hg).smul (show 0 ≤ y/4 by positivity)
  have d := (matched_Z.separable hf hg).smul (show 0 ≤ z/4 by positivity)
  have t := ((a.add b).add c).add d
  rw [sing_cost,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at t
  simp only [mul_zero,add_zero] at t
  rw [core_split e,pair_add,pair_add,pair_add,pair_scale,pair_scale,pair_scale,pair_scale]
  exact t

theorem pair_mass (hf : F.det = 1) (hg : G.det = 1) (A : Local) :
    cost A ≤ (localPair F G (projector A)).trace.re := by
  rw [projector_filter,← cost_filter hf hg A]
  exact cost_le_mass _

theorem core_trace_bound (hf : F.det = 1) (hg : G.det = 1) (hs : 0 ≤ s)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (e : x+y+z = 1-s) :
    1 ≤ (localPair F G (core s x y z)).trace.re := by
  have a := pair_mass hf hg sing
  have b := pair_mass hf hg tripX
  have c := pair_mass hf hg tripY
  have d := pair_mass hf hg tripZ
  rw [sing_cost] at a
  rw [matched_X.1] at b
  rw [matched_Y.1] at c
  rw [matched_Z.1] at d
  simp only [core,pair_add,pair_scale,trace_add,trace_smul,Complex.add_re,Complex.smul_re,
    smul_eq_mul]
  linarith only [e,mul_le_mul_of_nonneg_left a (show 0 ≤ 1+s by positivity),
    mul_le_mul_of_nonneg_left b hx,mul_le_mul_of_nonneg_left c hy,
    mul_le_mul_of_nonneg_left d hz]

theorem pair_det (hf : F.det = 1) (hg : G.det = 1) (ρ : Native) :
    (localPair F G ρ).det = ρ.det := by
  simp [localPair,conjugate,Matrix.det_mul,Matrix.det_conjTranspose,Matrix.det_kronecker,hf,hg]

theorem filtered_det (hf : F.det = 1) (hg : G.det = 1) (s x y z f : ℝ) :
    (f • localPair F G (core s x y z)).det.re = f^4*(1+s)*x*y*z/16 := by
  rw [Matrix.det_smul_of_tower,pair_det hf hg,core_det,Complex.smul_re,
    Complex.ofReal_re,smul_eq_mul]
  norm_num [Basis]
  ring

end Mediation.Herald
