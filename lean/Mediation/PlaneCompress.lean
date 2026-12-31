import Mediation.PlanePure

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Compress Alice's spectator labels on each pure component. An
unoccupied path contributes a zero column, so the compression is always
a contraction even when one path is deterministic. -/

variable {α β : Type} [Fintype α] [Fintype β]

def amp (b : α → Bool) (x : α → ℂ) (i : Bool) :=
  Real.sqrt (weight b (ray x) i)

def quotient (b : α → Bool) (x : α → ℂ) (j : α) := x j / amp b x (b j)

def path (b : α → Bool) (x : α → ℂ) : Matrix α Bool ℂ :=
  Matrix.of fun j i => if b j = i then quotient b x j else 0

def amps (p : Bool → ℝ) (i : Bool) : ℂ := p i

theorem amp_nn (b : α → Bool) (x : α → ℂ) (i : Bool) : 0 ≤ amp b x i :=
  Real.sqrt_nonneg _

theorem amp_sq (b : α → Bool) (x : α → ℂ) (i : Bool) :
    amp b x i ^ 2 = weight b (ray x) i := Real.sq_sqrt (weight_nn b (ray_pos _) _)

theorem amp_unit (b : α → Bool) {x : α → ℂ} (hx : ip x x = 1) :
    amp b x false ^ 2 + amp b x true ^ 2 = 1 := by
  rw [amp_sq,amp_sq,weight_total,ray_trace,hx,Complex.one_re]

theorem quotient_amp (b : α → Bool) (x : α → ℂ) (j : α) :
    quotient b x j * amps (amp b x) (b j) = x j := by
  unfold quotient amps
  by_cases he : amp b x (b j) = 0
  · have hh := weight_entry b (ray_pos x) j
    rw [← amp_sq,he] at hh
    simp [ray,vecMulVec] at hh
    have hz : x j = 0 := norm_eq_zero.mp (le_antisymm (by nlinarith only [hh]) (norm_nonneg _))
    simp [he,hz]
  exact div_mul_cancel₀ _ (by exact_mod_cast he)

theorem path_diag (b : α → Bool) (x : α → ℂ) (i : Bool) :
    ((path b x)ᴴ * path b x) i i = if amp b x i = 0 then 0 else 1 := by
  have he : ((path b x)ᴴ * path b x) i i =
      (weight b (ray x) i:ℂ) / (amp b x i : ℂ)^2 := by
    simp only [Matrix.mul_apply,weight,Complex.ofReal_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : b j = i
    · simp only [path,conjTranspose_apply,Matrix.of_apply,hj,ite_true,quotient,Complex.star_def,
        map_div₀,Complex.conj_ofReal,diag_real (ray_pos x)]
      simp only [ray,vecMulVec_apply,Pi.star_apply,Complex.star_def]
      ring
    · simp [path,hj]
  rw [he,← amp_sq,Complex.ofReal_pow]
  split
  next h => simp [h]
  next h => exact div_self (pow_ne_zero _ (by exact_mod_cast h))

theorem path_contracts (b : α → Bool) (x : α → ℂ) :
    (1-(path b x)ᴴ * path b x).PosSemidef := by
  let d : Bool → ℂ := fun i => if amp b x i = 0 then 1 else 0
  have he : 1-(path b x)ᴴ * path b x = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.sub_apply,Matrix.one_apply_eq,path_diag,Matrix.diagonal_apply_eq,d]
      split <;> simp
    rw [Matrix.sub_apply,Matrix.one_apply_ne hij,Matrix.diagonal_apply_ne _ hij,Matrix.mul_apply]
    have hz (k : α) : (path b x)ᴴ i k * path b x k j = 0 := by
      by_cases hk : b k = i
      · simp [path,hk,hij]
      · simp [path,hk]
    simp only [hz,Finset.sum_const_zero,sub_zero]
  rw [he]
  exact posSemidef_diagonal_iff.mpr fun i => ite_nonneg zero_le_one le_rfl

theorem path_law (b : α → Bool) (X : Bool → ℝ) (Y : β → ℝ) (C D : ℝ)
    (x : α → ℂ) (W : Sq β) [DecidableEq β] :
    law (X ∘ b) Y C D (ray x ⊗ₖ W) =
    (path b x ⊗ₖ (1 : Sq β)) * law X Y C D (ray (amps (amp b x)) ⊗ₖ W) *
      (path b x ⊗ₖ (1 : Sq β))ᴴ := by
  ext ⟨i,j⟩ ⟨k,l⟩
  let ρ := law X Y C D (ray (amps (amp b x)) ⊗ₖ W)
  have he : ((path b x ⊗ₖ (1 : Sq β)) * ρ * (path b x ⊗ₖ (1 : Sq β))ᴴ) (i,j) (k,l) =
      quotient b x i * ρ (b i,j) (b k,l) * conj (quotient b x k) := by
    cases hk : b k <;> simp [Matrix.mul_apply,Fintype.sum_prod_type,path,Matrix.one_apply,
      ite_mul,mul_ite,apply_ite (starRingEnd ℂ),hk]
  rw [he]
  simp only [ρ,law,Matrix.of_apply,kroneckerMap_apply,ray,vecMulVec_apply,
    Pi.star_apply,Complex.star_def,Function.comp_apply]
  have h₁ := quotient_amp b x i
  have h₂ := congrArg (starRingEnd ℂ) (quotient_amp b x k)
  rw [map_mul] at h₂
  linear_combination (conj (x k)*W j l*(damping C (X (b i)-X (b k)+(Y j-Y l)) *
    damping D (X (b i)-X (b k)) * rot 1 (X (b i)*Y j-X (b k)*Y l))) * -h₁ -
    (quotient b x i * amps (amp b x) (b i) * W j l *
    (damping C (X (b i)-X (b k)+(Y j-Y l)) * damping D (X (b i)-X (b k)) *
    rot 1 (X (b i)*Y j-X (b k)*Y l))) * h₂

theorem compressed [DecidableEq α] {A : Sq α} (ha : Binary A)
    {P : Matrix α Bool ℂ} (hp : (1-Pᴴ*P).PosSemidef) : Binary (Pᴴ*A*P) := by
  constructor
  · convert hp.add (ha.1.conjTranspose_mul_mul_same P) using 1
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one]
    abel
  · convert hp.add (ha.2.conjTranspose_mul_mul_same P) using 1
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one]
    abel

theorem compress_test [DecidableEq β] (P : Matrix α Bool ℂ) (ρ : Pair Bool β)
    (A B : Sq α) (L R : Sq β) :
    expectation ((P ⊗ₖ (1:Sq β))*ρ*(P ⊗ₖ (1:Sq β))ᴴ) (bell A B L R) =
      expectation ρ (bell (Pᴴ*A*P) (Pᴴ*B*P) L R) := by
  rw [expectation,expectation,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm,
    Matrix.mul_assoc ρ,conjTranspose_kronecker,conjTranspose_one,bell,bell]
  simp only [Matrix.mul_add,Matrix.add_mul,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]


theorem to_qubit {C D : ℝ} (r : Run)
    (h : ∀ (p : Bool → ℝ) (y : Fin r.n → ℂ) (A B : Sq Bool),
      (∀ i, 0 ≤ p i) → p false ^ 2 + p true ^ 2 = 1 → ip y y = 1 → Binary A → Binary B →
      |expectation (law r.loc r.Y C D (ray (amps p) ⊗ₖ ray y))
        (bell A B (r.B false) (r.B true))| ≤ 2) :
    |score r C D| ≤ 2 := by
  rw [measured,matter_law]
  suffices hh : Tested (r.loc ∘ r.branch) r.Y C D (bell (r.A false) (r.A true)
      (r.B false) (r.B true)) r.input by
    simpa [Tested,r.norm] using hh
  apply pure_suffices r.sep
  intro x y hx hy
  rw [Tested,path_law,compress_test,trace_kronecker,ray_trace,ray_trace,hx,hy,one_mul,
    Complex.one_re,mul_one]
  exact h _ y _ _ (amp_nn r.branch x) (amp_unit _ hx) hy
    (compressed (r.ha _) (path_contracts _ _)) (compressed (r.ha _) (path_contracts _ _))

end Mediation.Planes
