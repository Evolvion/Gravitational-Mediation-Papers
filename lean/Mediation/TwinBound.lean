import Mediation.TwinMarginal

/-! Transfer from pointwise positive joint states to the integrated
marginal, then to every separable input. The deterministic bound is
homogeneous in the input trace. -/

noncomputable section
namespace Mediation.Twin
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000

variable {α β : Type} [Fintype α] [Fintype β]

theorem expected_sum {ι : Type} [Fintype ι] (ρ : ι → Sq α) (M : Sq α) :
    expectation (∑ i, ρ i) M = ∑ i, expectation (ρ i) M := by
  simp only [expectation,Finset.sum_mul,trace_sum,Complex.re_sum]

theorem average_exp {σ : ℝ → Sq α} {ρ : Sq α} (M : Sq α)
    (hi : ∀ v w, Integrable (fun p => σ p v w) volume)
    (he : ∀ v w, (∫ p, σ p v w) = ρ v w) :
    Integrable (fun p => expectation (σ p) M) volume ∧
      (∫ p, expectation (σ p) M) = expectation ρ M := by
  have h₁ (i j : α) := (hi i j).mul_const (M j i)
  have h₂ (i : α) : Integrable (fun p => ∑ j, σ p i j*M j i) volume :=
    integrable_finsetSum _ (fun j _ => h₁ i j)
  have h₃ : Integrable (fun p => ∑ i, ∑ j, σ p i j*M j i) volume :=
    integrable_finsetSum _ (fun i _ => h₂ i)
  refine ⟨h₃.re,?_⟩
  change (∫ p, RCLike.re (∑ i, ∑ j, σ p i j*M j i)) = _
  rw [integral_re h₃,integral_finsetSum _ (fun i _ => h₂ i)]
  apply congrArg Complex.re
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => h₁ i j)]
  simp_rw [integral_mul_const,he]

theorem average_bound [DecidableEq α] {σ : ℝ → Sq α} {ρ : Sq α} {M : Sq α}
    (hi : ∀ v w, Integrable (fun p => σ p v w) volume)
    (he : ∀ v w, (∫ p, σ p v w) = ρ v w)
    (hb : ∀ p, |expectation (σ p) M| ≤ 2*(σ p).trace.re) :
    |expectation ρ M| ≤ 2*ρ.trace.re := by
  obtain ⟨h₁,h₂⟩ := average_exp M hi he
  obtain ⟨h₃,h₄⟩ := average_exp 1 hi he
  simp only [expectation,Matrix.mul_one] at h₃ h₄
  rw [← h₂,← h₄,← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono h₁.abs (h₃.const_mul _) hb)

variable [DecidableEq α] [DecidableEq β]

theorem model_bound (s : Model) (b : α → Bool) (Y : β → ℝ)
    {A B : Sq α} {L R : Sq β} (ha : Binary A) (hb : Binary B) (hl : Binary L) (hr : Binary R)
    {U : Sq α} {W : Sq β} (hu : U.PosSemidef) (hw : W.PosSemidef) (he : s.a = weight b U) :
    |expectation (law (s.x ∘ b) Y s.C s.D (U ⊗ₖ W)) (bell A B L R)| ≤ 2*(U ⊗ₖ W).trace.re := by
  rw [← law_trace (s.x ∘ b) Y s.C s.D (U ⊗ₖ W)]
  apply average_bound (s.marginal_int b hu he Y W) (s.marginal_exact b hu he Y W)
  exact fun p => extension_bound ha hb hl hr (s.positive b Y hu hw p) (s.symmetry b Y _ _ _)

theorem product_bound {x : Bool → ℝ} {C D : ℝ} (hc : 0<C) (hf : Feasible (scaleH x C) (decayD x D))
    (b : α → Bool) (Y : β → ℝ)
    {A B : Sq α} {L R : Sq β} (ha : Binary A) (hb : Binary B) (hl : Binary L) (hr : Binary R)
    {U : Sq α} {W : Sq β} (hu : U.PosSemidef) (hw : W.PosSemidef) :
    |expectation (law (x ∘ b) Y C D (U ⊗ₖ W)) (bell A B L R)| ≤ 2*(U ⊗ₖ W).trace.re := by
  by_cases he : U=0
  · rw [he,zero_kronecker,law_zero]
    simp [expectation]
  obtain ⟨m,hm⟩ := feasible (div_nonneg (sq_nonneg _) (by positivity)) hf
  let s : Model := ⟨x,C,D,hc,weight b U,weight_nn b hu,weight_pos b hu he,m,hm⟩
  exact model_bound s b Y ha hb hl hr hu hw rfl

theorem separable_bound {x : Bool → ℝ} {C D : ℝ} (hc : 0<C)
    (hf : Feasible (scaleH x C) (decayD x D)) (b : α → Bool) (Y : β → ℝ)
    {A B : Sq α} {L R : Sq β} (ha : Binary A) (hb : Binary B) (hl : Binary L) (hr : Binary R)
    {ρ : Pair α β} (hs : Separable ρ) :
    |expectation (law (x ∘ b) Y C D ρ) (bell A B L R)| ≤ 2*ρ.trace.re := by
  obtain ⟨n,U,W,hu,hw,hρ⟩ := hs
  have he : ρ = ∑ i, U i ⊗ₖ W i := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [Matrix.sum_apply,kronecker_apply,hρ]
  rw [he,law_sum,expected_sum,trace_sum,Complex.re_sum,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun i _ => product_bound hc hf b Y ha hb hl hr (hu i) (hw i)

theorem raw_bound {C D : ℝ} (hc : 0<C) (r : Run)
    (hf : Feasible (scaleH r.loc C) (decayD r.loc D)) : |score r C D| ≤ 2 := by
  rw [measured,matter_law]
  exact (separable_bound hc hf r.branch r.Y (r.ha _) (r.ha _) (r.hb _) (r.hb _) r.sep).trans_eq
    (by rw [r.norm,Complex.one_re,mul_one])

end Mediation.Twin
