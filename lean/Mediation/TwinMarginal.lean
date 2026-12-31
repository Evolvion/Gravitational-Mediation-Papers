import Mediation.TwinWeights

/-! The exact one-copy marginal. The change of variable for each
discarded path is justified by its own integrable Gaussian bound.
No truncation in momentum or in the size of the spectator is needed. -/

noncomputable section
namespace Mediation.Twin
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000

variable {α β : Type}

def law (X : α → ℝ) (Y : β → ℝ) (C D : ℝ) (ρ : Pair α β) : Pair α β :=
  Matrix.of fun z w => ρ z w * (damping C (X z.1-X w.1+(Y z.2-Y w.2)) *
    damping D (X z.1-X w.1) * rot 1 (X z.1*Y z.2-X w.1*Y w.2))

theorem law_zero (X : α → ℝ) (Y : β → ℝ) (C D : ℝ) : law X Y C D 0 = 0 := by
  ext i j
  simp [law]

theorem law_sum {ι : Type} [Fintype ι] (X : α → ℝ) (Y : β → ℝ) (C D : ℝ)
    (ρ : ι → Pair α β) :
    law X Y C D (∑ i, ρ i) = ∑ i, law X Y C D (ρ i) := by
  ext i j
  simp only [law,Matrix.of_apply,Matrix.sum_apply,Finset.sum_mul]

theorem matter_law (r : Run) (C D : ℝ) :
    matter r C D = law (r.loc ∘ r.branch) r.Y C D r.input := by
  ext z w
  rw [raw_entry]
  rfl

variable [Fintype α] [Fintype β]

theorem law_trace (X : α → ℝ) (Y : β → ℝ) (C D : ℝ) (ρ : Pair α β) :
    (law X Y C D ρ).trace = ρ.trace := by
  simp [trace,law,damping,rot]

namespace Model
variable (s : Model)

theorem characteristic (c : ℂ) (d : ℝ) :
    (∫ t, (s.f t:ℂ) * (c*rot d t)) = c*damping s.C d := by
  have hh := mean c d s.v
  rw [integral_gaussianReal_eq_integral_smul s.var_ne,s.var_eq] at hh
  simpa only [Complex.real_smul,f] using hh

theorem displaced (b : α → Bool) {U : Sq α} (hu : U.PosSemidef) (ha : s.a = weight b U)
    (i k : Bool) (y z : ℝ) :
    (∫ p, ∑ j, U j j * s.channel i k (b j) y z (p+s.x (b j))) =
      damping s.C (s.x i-s.x k+(y-z)) *
        damping s.D (s.x i-s.x k) * rot 1 (s.x i*y-s.x k*z) := by
  have h₁ (j : α) := s.piece_int b hu ha i k j y z
  have h₂ (j : α) := (h₁ j).comp_add_right (s.x (b j))
  calc
    _ = ∫ p, ∑ j, U j j * s.channel i k (b j) y z p := by
      rw [integral_finsetSum _ (fun j _ => h₂ j),integral_finsetSum _ (fun j _ => h₁ j)]
      apply Finset.sum_congr rfl
      intro j _
      exact integral_add_right_eq_self (fun t => U j j * s.channel i k (b j) y z t) _
    _ = _ := by
      simp_rw [s.fused b hu ha i k y z]
      rw [s.characteristic]
      ring

variable [DecidableEq α] [DecidableEq β]

def reduced (b : α → Bool) (Y : β → ℝ) (U : Sq α) (W : Sq β) (p : ℝ) :=
  marginal (s.extension b Y U W p)

theorem marginal_int (b : α → Bool) {U : Sq α} (hu : U.PosSemidef) (ha : s.a = weight b U)
    (Y : β → ℝ) (W : Sq β) (v w : α × β) :
    Integrable (fun p => s.reduced b Y U W p v w) volume := by
  obtain ⟨i,l⟩ := v
  obtain ⟨k,m⟩ := w
  simp only [reduced,s.compression]
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro j _
  exact (s.piece_int b hu ha _ _ j _ _).comp_add_right (s.x (b j))

theorem marginal_exact (b : α → Bool) {U : Sq α} (hu : U.PosSemidef) (ha : s.a = weight b U)
    (Y : β → ℝ) (W : Sq β) (v w : α × β) :
    (∫ p, s.reduced b Y U W p v w) = law (s.x ∘ b) Y s.C s.D (U ⊗ₖ W) v w := by
  obtain ⟨i,l⟩ := v
  obtain ⟨k,m⟩ := w
  simp only [reduced,s.compression]
  rw [integral_const_mul,s.displaced b hu ha]
  rfl

end Model
end Mediation.Twin
