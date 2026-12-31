import Mediation.PPTBell

/-! Any positive symmetric extension to a second copy of Alice
bounds raw CHSH. No trace normalization, projectivity or restriction
to a one-dimensional path eigenspace is used. -/

noncomputable section
namespace Mediation.Twin
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000

variable {α β : Type} [Fintype α] [Fintype β]

abbrev Joint (α β : Type) := Pair (α × α) β
def Symmetric (ρ : Joint α β) := ∀ i j k l b d,
  ρ ((i,j),b) ((k,l),d) = ρ ((j,i),b) ((l,k),d)

def marginal (ρ : Joint α β) : Pair α β :=
  Matrix.of fun s t => ∑ j, ρ ((s.1,j),s.2) ((t.1,j),t.2)

theorem triple_sum (f : ((α × α) × β) → ℂ) :
    ∑ i, f i = ∑ s : α × β, ∑ j : α, f ((s.1,j),s.2) := by
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem marginal_trace (ρ : Joint α β) : (marginal ρ).trace = ρ.trace := by
  rw [trace,trace,triple_sum (ρ.diag)]
  rfl

variable [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
theorem left_expect (ρ : Joint α β) (A : Sq α) (B : Sq β) :
    expectation ρ ((A ⊗ₖ (1 : Sq α)) ⊗ₖ B) = expectation (marginal ρ) (A ⊗ₖ B) := by
  unfold expectation
  apply congrArg Complex.re
  simp only [trace,diag_apply,Matrix.mul_apply,triple_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp [kroneckerMap_apply,Matrix.one_apply,marginal,ite_mul,mul_ite,Finset.sum_mul]

omit [DecidableEq β] in
theorem right_expect {ρ : Joint α β} (hs : Symmetric ρ) (A : Sq α) (B : Sq β) :
    expectation ρ (((1 : Sq α) ⊗ₖ A) ⊗ₖ B) = expectation (marginal ρ) (A ⊗ₖ B) := by
  rw [← left_expect]
  let e := Equiv.prodCongr (Equiv.prodComm α α) (Equiv.refl β)
  unfold expectation
  apply congrArg Complex.re
  simp only [trace,diag_apply,Matrix.mul_apply]
  apply Fintype.sum_equiv e
  rintro ⟨⟨i,j⟩,b⟩
  apply Fintype.sum_equiv e
  rintro ⟨⟨k,l⟩,d⟩
  change ρ ((i,j),b) ((k,l),d) * ((1:Sq α) k i * A l j * B d b) =
    ρ ((j,i),b) ((l,k),d) * (A l j * (1:Sq α) k i * B d b)
  rw [hs,mul_comm (A l j)]

omit [DecidableEq β] in
theorem jbinary {A : Sq α} (ha : Binary A) :
    Binary (A ⊗ₖ (1 : Sq α)) ∧ Binary ((1 : Sq α) ⊗ₖ A) := by
  have hp := Matrix.PosSemidef.one (n:=α) (R:=ℂ)
  have h₁ := ha.1.kronecker hp
  have h₂ := ha.2.kronecker hp
  have h₃ := hp.kronecker ha.1
  have h₄ := hp.kronecker ha.2
  simp only [sub_left,sub_right,add_kronecker,kronecker_add,one_kronecker_one] at h₁ h₂ h₃ h₄
  exact ⟨⟨h₁,h₂⟩,h₃,h₄⟩

omit [DecidableEq α] [DecidableEq β] in
theorem exp_add_pair (ρ A B : Pair α β) :
    expectation ρ (A+B) = expectation ρ A + expectation ρ B := by
  rw [expectation,expectation,expectation,mul_add,trace_add,Complex.add_re]

theorem commuting_bound {A B : Sq α} {C D : Sq β} (ha : Binary A) (hb : Binary B)
    (hc : Binary C) (hd : Binary D) (hm : A*B=B*A) {ρ : Pair α β} (hp : ρ.PosSemidef) :
    |expectation ρ (bell A B C D)| ≤ 2*ρ.trace.re := by
  have h₁ := quadratic hp (hermitian_bell (hermitian ha) (hermitian hb)
    (hermitian hc) (hermitian hd))
  have hl := mean_nonneg hp (loss_positive ha hb hc hd)
  have he : loss A B C D + bell A B C D * bell A B C D = 1+1+1+1 := by
    simp only [loss,bell,add_mul,mul_add,sub_mul,mul_sub,← mul_kronecker_mul,hm]
    simp only [sub_left,sub_right,add_kronecker,kronecker_add,one_kronecker_one]
    abel
  have hh := congrArg (expectation ρ) he
  have hu : expectation ρ 1 = ρ.trace.re := by rw [expectation,Matrix.mul_one]
  simp only [exp_add_pair,hu] at hh
  linarith only [h₁,hl,hh]

theorem extension_bound {A B : Sq α} {C D : Sq β} (ha : Binary A) (hb : Binary B)
    (hc : Binary C) (hd : Binary D) {ρ : Joint α β} (hp : ρ.PosSemidef) (hs : Symmetric ρ) :
    |expectation (marginal ρ) (bell A B C D)| ≤ 2*(marginal ρ).trace.re := by
  have hm : (A ⊗ₖ (1 : Sq α)) * ((1 : Sq α) ⊗ₖ B) =
      ((1 : Sq α) ⊗ₖ B) * (A ⊗ₖ (1 : Sq α)) := by
    rw [← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
      Matrix.mul_one,Matrix.one_mul]
  have hh := commuting_bound (jbinary ha).1 (jbinary hb).2 hc hd hm hp
  rw [bell,exp_add_pair,left_expect,right_expect hs] at hh
  rw [bell,exp_add_pair,marginal_trace]
  exact hh

end Mediation.Twin
