import Mediation.PlaneCompress

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Extreme binary observables on the compressed qubit. A direct
two-by-two determinant bound yields an explicit convex decomposition. -/

structure Axis where
  z : ℝ
  w : ℂ
  unit : z^2 + ‖w‖^2 = 1

def polar (z : ℝ) (w : ℂ) : Sq Bool := Matrix.of fun i j =>
  match i, j with
  | false, false => z
  | true, true => -(z:ℂ)
  | true, false => w
  | false, true => conj w

def Axis.spin (a : Axis) := polar a.z a.w

theorem Axis.binary (a : Axis) : Binary a.spin := by
  apply observable
  · rw [IsHermitian]
    ext i j
    cases i <;> cases j <;> simp [spin,polar]
  have h : (a.z:ℂ)^2 + (Complex.normSq a.w:ℂ) = 1 := by
    have hh := a.unit
    rw [Complex.sq_norm] at hh
    exact_mod_cast hh
  ext i j
  cases i <;> cases j <;> simp [spin,polar,Matrix.mul_apply,Complex.mul_conj]
  all_goals first | ring1 | linear_combination h | linear_combination h + Complex.mul_conj a.w

theorem direction (z : ℝ) (w : ℂ) :
    ∃ (r : ℝ) (a : Axis), 0 ≤ r ∧ r^2 = z^2 + ‖w‖^2 ∧ z = r*a.z ∧ w = r*a.w := by
  let r := Real.sqrt (z^2 + ‖w‖^2)
  have he : r^2 = z^2 + ‖w‖^2 := Real.sq_sqrt (by positivity)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  rcases hr.eq_or_lt with hz|hp
  · have h₁ : z = 0 := by nlinarith only [hz,he,sq_nonneg ‖w‖]
    have h₂ : w = 0 := norm_eq_zero.mp (by nlinarith only [hz,he,sq_nonneg z])
    exact ⟨r,⟨1,0,by simp⟩,hr,he,by simp [← hz,h₁],by simp [← hz,h₂]⟩
  have hh : (z/r)^2 + ‖w/(r:ℂ)‖^2 = 1 := by
    rw [norm_div,Complex.norm_of_nonneg hr,div_pow,div_pow,← add_div,← he,div_self (by positivity)]
  exact ⟨r,⟨z/r,w/r,hh⟩,hr,he,(mul_div_cancel₀ _ hp.ne').symm,
    (mul_div_cancel₀ _ (by exact_mod_cast hp.ne' : (r:ℂ) ≠ 0)).symm⟩

theorem polar_eq (r : ℝ) (a : Axis) : polar (r*a.z) (r*a.w) = r • a.spin := by
  ext i j
  cases i <;> cases j <;> simp [polar,Axis.spin,Complex.real_smul]

theorem det_bound {A : Sq Bool} (ha : A.PosSemidef) :
    ‖A true false‖^2 ≤ (A false false).re * (A true true).re := by
  have h := (Complex.nonneg_iff.mp (ha.submatrix (fun i : Fin 2 => decide (i=1))).det_nonneg).1
  rw [Matrix.det_fin_two] at h
  change 0 ≤ (A false false*A true true-A false true*A true false).re at h
  have hh : A false true = conj (A true false) := (ha.isHermitian.apply _ _).symm
  rw [hh,mul_comm (conj _),Complex.mul_conj,Complex.sub_re,Complex.ofReal_re,Complex.mul_re,
    ← Complex.sq_norm] at h
  have hz : (A true true).im = 0 := Complex.conj_eq_iff_im.mp (ha.isHermitian.apply _ _)
  rw [hz,mul_zero,sub_zero] at h
  exact sub_nonneg.mp h

theorem radius {A : Sq Bool} (ha : Binary A) (c z r : ℝ)
    (hc : c = ((A false false).re+(A true true).re)/2)
    (hz : z = ((A false false).re-(A true true).re)/2)
    (hr : r^2 = z^2 + ‖A true false‖^2) : |c| ≤ 1-r := by
  have h₁ := det_bound ha.1
  have h₂ := det_bound ha.2
  have h₃ := diag_nn ha.1 false
  have h₄ := diag_nn ha.1 true
  have h₅ := diag_nn ha.2 false
  have h₆ := diag_nn ha.2 true
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply_eq,Matrix.one_apply_ne
    (by decide : true ≠ false),zero_add,zero_sub,norm_neg,Complex.add_re,Complex.sub_re,
    Complex.one_re] at h₁ h₂ h₃ h₄ h₅ h₆
  subst c z
  rw [abs_le]
  constructor
  · apply le_of_not_gt
    intro hn
    nlinarith only [hr,h₁,mul_pos (show 0 < r-(1+((A false false).re+(A true true).re)/2) by
      linarith only [hn]) (show 0 < r+(1+((A false false).re+(A true true).re)/2) by
      linarith only [hn,h₃,h₄])]
  · apply le_of_not_gt
    intro hn
    nlinarith only [hr,h₂,mul_pos (show 0 < r-(1-((A false false).re+(A true true).re)/2) by
      linarith only [hn]) (show 0 < r+(1-((A false false).re+(A true true).re)/2) by
      linarith only [hn,h₅,h₆])]

theorem scalar_binary {c : ℝ} (hc : |c| ≤ 1) : Binary (c • (1:Sq Bool)) := by
  constructor
  · simpa only [add_smul,one_smul] using (Matrix.PosSemidef.one (n:=Bool) (R:=ℂ)).smul
      (show 0 ≤ 1+c by linarith only [(abs_le.mp hc).1])
  · simpa only [sub_smul,one_smul] using (Matrix.PosSemidef.one (n:=Bool) (R:=ℂ)).smul
      (show 0 ≤ 1-c by linarith only [(abs_le.mp hc).2])

theorem qubit_mix {A : Sq Bool} (ha : Binary A) :
    ∃ (r c : ℝ) (a : Axis), 0 ≤ r ∧ r ≤ 1 ∧ |c| ≤ 1 ∧
      A = r • a.spin + (1-r) • (c • (1:Sq Bool)) := by
  let t := ((A false false).re+(A true true).re)/2
  let z := ((A false false).re-(A true true).re)/2
  obtain ⟨r,a,hr,hr',hz,hw⟩ := direction z (A true false)
  have ht := radius ha t z r rfl rfl hr'
  have hn := (abs_nonneg t).trans ht
  have hc : |t/(1-r)| ≤ 1 ∧ (1-r)*(t/(1-r))=t := by
    rcases hn.eq_or_lt with he|hp
    · have h₀ : t=0 := abs_eq_zero.mp (le_antisymm (ht.trans_eq he.symm) (abs_nonneg _))
      simp [h₀]
    exact ⟨by rw [abs_div,abs_of_pos hp]; exact (div_le_one hp).mpr ht,mul_div_cancel₀ _ hp.ne'⟩
  refine ⟨r,t/(1-r),a,hr,by linarith only [hn],hc.1,?_⟩
  rw [smul_smul,hc.2,← polar_eq,← hz,← hw]
  have h₀ : ((A false false).re:ℂ) = A false false :=
    Complex.conj_eq_iff_re.mp ((hermitian ha).apply _ _)
  have h₁ : ((A true true).re:ℂ) = A true true :=
    Complex.conj_eq_iff_re.mp ((hermitian ha).apply _ _)
  have h₂ : A false true = conj (A true false) := ((hermitian ha).apply _ _).symm
  ext i j
  cases i <;> cases j <;> simp [polar,Complex.real_smul,h₂,t,z,h₀,h₁] <;> ring

end Mediation.Planes
