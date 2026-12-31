import Mediation.PlaneSpin

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! It suffices to control the two nonconstant spin settings.
Scalar settings are discharged by the commuting Bell inequality. -/

variable {β : Type} [Fintype β]

theorem law_positive {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (X : Bool → ℝ) (Y : β → ℝ) {ρ : Pair Bool β} (hr : ρ.PosSemidef) :
    (law X Y C D ρ).PosSemidef := by
  convert Scalar.positive (add_nonneg hc hd) hc (g:=C) (by nlinarith) 1 X Y
    (by norm_num : (0:ℝ) ≤ 1) hr using 1
  ext s t
  simp only [law,Scalar.evolve,Scalar.raw,hadamard_apply,of_apply,damping,rot,← Complex.exp_add]
  rw [mul_comm _ (ρ s t)]
  congr 2
  push_cast
  ring

theorem exp_smul (ρ M : Pair Bool β) (c : ℝ) :
    expectation ρ (c • M) = c * expectation ρ M := by
  rw [expectation,expectation,Matrix.mul_smul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]

theorem mix_bound {ρ X Y : Pair Bool β} {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1)
    (h₁ : |expectation ρ X| ≤ 2) (h₂ : |expectation ρ Y| ≤ 2) :
    |expectation ρ (r • X + (1-r) • Y)| ≤ 2 := by
  rw [exp_add_pair,exp_smul,exp_smul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg (sub_nonneg.mpr hs)]
  linarith only [mul_le_mul_of_nonneg_left h₁ hr,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hs)]

omit [Fintype β] in
theorem fixed_mix (r : ℝ) (X : Pair Bool β) : r • X + (1-r) • X = X := by
  rw [← add_smul,add_sub_cancel,one_smul]

theorem mix_first {ρ : Pair Bool β} (A B T : Sq Bool) (L R : Sq β) {r : ℝ}
    (hr : 0 ≤ r) (hs : r ≤ 1)
    (h₁ : |expectation ρ (bell A B L R)| ≤ 2) (h₂ : |expectation ρ (bell T B L R)| ≤ 2) :
    |expectation ρ (bell (r • A + (1-r) • T) B L R)| ≤ 2 := by
  have hh := mix_bound hr hs h₁ h₂
  rw [bell,bell,smul_add,smul_add,add_add_add_comm,fixed_mix] at hh
  rw [bell,add_kronecker,smul_kronecker,smul_kronecker]
  exact hh

theorem mix_second {ρ : Pair Bool β} (A B T : Sq Bool) (L R : Sq β) {r : ℝ}
    (hr : 0 ≤ r) (hs : r ≤ 1)
    (h₁ : |expectation ρ (bell A B L R)| ≤ 2) (h₂ : |expectation ρ (bell A T L R)| ≤ 2) :
    |expectation ρ (bell A (r • B + (1-r) • T) L R)| ≤ 2 := by
  have hh := mix_bound hr hs h₁ h₂
  rw [bell,bell,smul_add,smul_add,add_add_add_comm,fixed_mix] at hh
  rw [bell,add_kronecker,smul_kronecker,smul_kronecker]
  exact hh

variable [DecidableEq β] {A B : Sq Bool} {L R : Sq β} {ρ : Pair Bool β}

theorem commute (ha : Binary A) (hb : Binary B) (hl : Binary L) (hr : Binary R)
    (hm : A*B=B*A) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    |expectation ρ (bell A B L R)| ≤ 2 := by
  simpa [ht] using commuting_bound ha hb hl hr hm hp

theorem extremal (ha : Binary A) (hb : Binary B) (hl : Binary L) (hr : Binary R)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (h : ∀ a b : Axis, |expectation ρ (bell a.spin b.spin L R)| ≤ 2) :
    |expectation ρ (bell A B L R)| ≤ 2 := by
  obtain ⟨r,c,a,hr₀,hr₁,hc,he⟩ := qubit_mix ha
  rw [he]
  apply mix_first _ _ _ _ _ hr₀ hr₁
  · obtain ⟨s,d,b,hs₀,hs₁,hd,hf⟩ := qubit_mix hb
    rw [hf]
    apply mix_second _ _ _ _ _ hs₀ hs₁ (h a b)
    exact commute a.binary (scalar_binary hd) hl hr
      (by rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]) hp ht
  exact commute (scalar_binary hc) hb hl hr
    (by rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]) hp ht

omit [DecidableEq β] in
theorem state_norm {p : Bool → ℝ} {y : β → ℂ} (X : Bool → ℝ) (Y : β → ℝ) (C D : ℝ)
    (hp : p false ^ 2 + p true ^ 2 = 1) (hy : ip y y = 1) :
    (law X Y C D (ray (amps p) ⊗ₖ ray y)).trace = 1 := by
  rw [law_trace,trace_kronecker,ray_trace y,hy,mul_one]
  rw [ray_trace,ip,dotProduct,Fintype.sum_bool]
  simp only [amps,Pi.star_apply,Complex.star_def,Complex.conj_ofReal,← sq,add_comm]
  exact_mod_cast hp

theorem to_spins {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D) (r : Run)
    (h : ∀ (p : Bool → ℝ) (y : Fin r.n → ℂ) (a b : Axis),
      (∀ i, 0 ≤ p i) → p false ^ 2 + p true ^ 2 = 1 → ip y y = 1 →
      |expectation (law r.loc r.Y C D (ray (amps p) ⊗ₖ ray y))
        (bell a.spin b.spin (r.B false) (r.B true))| ≤ 2) :
    |score r C D| ≤ 2 := by
  apply to_qubit
  intro p y A B hn hp hy ha hb
  apply extremal ha hb (r.hb _) (r.hb _)
    (law_positive hc hd _ _ ((ray_pos _).kronecker (ray_pos _))) (state_norm _ _ _ _ hp hy)
  exact fun a b => h p y a b hn hp hy

end Mediation.Planes
