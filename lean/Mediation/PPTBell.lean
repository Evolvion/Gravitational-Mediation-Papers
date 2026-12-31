import Mediation.BinaryEffects

/-! Any finite state positive under partial transpose satisfies CHSH for
arbitrary binary observables. Adding the two square estimates reverses
the order on Bob's side and cancels the commutator. -/

noncomputable section
namespace Mediation.Overlap
open scoped Matrix ComplexOrder ComplexConjugate Kronecker
open Matrix Mediation.Field Finset
set_option maxHeartbeats 5400000
variable {α β : Type}

theorem sub_left (A B : Sq α) (C : Sq β) :
    (A-B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [sub_mul]

theorem sub_right (A : Sq α) (C D : Sq β) :
    A ⊗ₖ (C-D) = A ⊗ₖ C - A ⊗ₖ D := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [mul_sub]

theorem trans_add (X Y : Pair α β) : transposeB (X+Y) = transposeB X + transposeB Y := rfl
theorem trans_kron (X : Sq α) (Y : Sq β) : transposeB (X ⊗ₖ Y) = X ⊗ₖ Yᵀ := rfl

def bell (A B : Sq α) (C D : Sq β) := A ⊗ₖ (C+D) + B ⊗ₖ (C-D)

theorem trans_bell (A B : Sq α) (C D : Sq β) :
    transposeB (bell A B C D) = bell A B Cᵀ Dᵀ := rfl

theorem hermitian_bell {A B : Sq α} {C D : Sq β} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : C.IsHermitian) (hd : D.IsHermitian) : (bell A B C D).IsHermitian := by
  rw [IsHermitian,bell,conjTranspose_add,conjTranspose_kronecker,conjTranspose_kronecker,
    ha.eq,hb.eq,(hc.add hd).eq,(hc.sub hd).eq]

variable [Fintype α] [Fintype β]

theorem transfer (ρ T : Pair α β) : expectation (transposeB ρ) T = expectation ρ (transposeB T) := by
  let swap : ((α × β) × (α × β)) ≃ ((α × β) × (α × β)) :=
    ⟨fun e => ((e.1.1,e.2.2),(e.2.1,e.1.2)),fun e => ((e.1.1,e.2.2),(e.2.1,e.1.2)),
      fun _ => rfl,fun _ => rfl⟩
  unfold expectation
  apply congrArg Complex.re
  simp only [trace,diag_apply,Matrix.mul_apply,← Fintype.sum_prod_type']
  exact Fintype.sum_equiv swap _ _ (by intro i; rfl)

variable [DecidableEq α] [DecidableEq β]

def loss (A B : Sq α) (C D : Sq β) :=
  (1-A*A) ⊗ₖ ((C+D)*(C+D)) + (1-B*B) ⊗ₖ ((C-D)*(C-D)) +
  (1+1+(A*B+B*A)) ⊗ₖ (1-C*C) + (1+1-(A*B+B*A)) ⊗ₖ (1-D*D)

theorem loss_positive {A B : Sq α} {C D : Sq β} (ha : Binary A) (hb : Binary B)
    (hc : Binary C) (hd : Binary D) : (loss A B C D).PosSemidef := by
  have p := (defect ha).kronecker (square ((hermitian hc).add (hermitian hd)))
  have q := (defect hb).kronecker (square ((hermitian hc).sub (hermitian hd)))
  exact (((p.add q).add ((both ha hb).1.kronecker (defect hc)))).add
    ((both ha hb).2.kronecker (defect hd))

theorem cancel (A B : Sq α) (C D : Sq β) :
    loss A B C D + loss A B C D + bell A B C D * bell A B C D +
    transposeB (bell A B Cᵀ Dᵀ * bell A B Cᵀ Dᵀ) =
    1+1+1+1+1+1+1+1 := by
  simp only [loss,bell,add_mul,mul_add,sub_mul,mul_sub,← mul_kronecker_mul,trans_add,
    trans_kron,transpose_mul,transpose_add,transpose_sub,transpose_transpose]
  simp only [sub_left,sub_right,add_kronecker,kronecker_add,one_kronecker_one]
  abel

theorem ppt_chsh {A B : Sq α} {C D : Sq β} (ha : Binary A) (hb : Binary B)
    (hc : Binary C) (hd : Binary D) {ρ : Pair α β} (hp : ρ.PosSemidef)
    (hn : ρ.trace = 1) (ht : (transposeB ρ).PosSemidef) :
    |expectation ρ (bell A B C D)| ≤ 2 := by
  have h1 := quadratic hp (hermitian_bell (hermitian ha) (hermitian hb)
    (hermitian hc) (hermitian hd))
  have h2 := quadratic ht (hermitian_bell (hermitian ha) (hermitian hb)
    (hermitian hc).transpose (hermitian hd).transpose)
  have he : transposeB (bell A B Cᵀ Dᵀ) = bell A B C D := by
    rw [trans_bell,transpose_transpose,transpose_transpose]
  have htr : (transposeB ρ).trace = ρ.trace := rfl
  rw [transfer,he,transfer,htr] at h2
  have hl := mean_nonneg hp (loss_positive ha hb hc hd)
  have ce := congrArg (expectation ρ) (cancel A B C D)
  have add (X Y : Pair α β) : expectation ρ (X+Y) = expectation ρ X + expectation ρ Y := by
    rw [expectation,expectation,expectation,mul_add,trace_add,Complex.add_re]
  have one : expectation ρ 1 = 1 := by rw [expectation,Matrix.mul_one,hn,Complex.one_re]
  simp only [add,one] at ce
  rw [hn,Complex.one_re] at h1 h2
  linarith only [h1,h2,hl,ce]

end Mediation.Overlap
