import Mediation.KrylovClosure

/-! Reduction from actual complex displacement coordinates and an arbitrary
contractive decoder to the normal Hessenberg response theorem. The weight
vector includes the coherent-state Gaussian factors. -/

noncomputable section
namespace Mediation.Krylov
open Matrix Finset Mediation.Fock
open scoped Matrix ComplexConjugate
set_option maxHeartbeats 3200000

variable {n : ℕ} {a : Points n} {v : Register n} {U : Op n} {δ : ℝ}

theorem reduced_star (a : Points n) (U : Op n) :
    (reduced a U)ᴴ = reduced (star a) U := by
  rw [reduced,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    diagonal_conjTranspose,Matrix.mul_assoc,reduced]

theorem diagonalize (hu : Uᴴ * U = 1) (a : Points n) :
    SemiconjBy U (reduced a U) (diagonal a) := by
  rw [SemiconjBy,reduced,← Matrix.mul_assoc,mul_eq_one_comm.mp hu,Matrix.one_mul]

theorem reduced_normal (hu : Uᴴ * U = 1) (a : Points n) :
    reduced a U * (reduced a U)ᴴ = (reduced a U)ᴴ * reduced a U := by
  rw [reduced_star]
  have commute : diagonal a * diagonal (star a) = diagonal (star a) * diagonal a := by
    simp only [diagonal_mul_diagonal,mul_comm]
  have he := ((diagonalize hu a).mul_right (diagonalize hu (star a))).eq
  rw [commute,← ((diagonalize hu (star a)).mul_right (diagonalize hu a)).eq] at he
  have hh := congrArg (fun M => Uᴴ * M) he
  simpa only [← Matrix.mul_assoc,hu,Matrix.one_mul] using hh

theorem reduced_small (hu : Uᴴ * U = 1) (ha : ∀ i, ‖a i‖ ≤ δ) (i j : Idx n) :
    ‖reduced a U i j‖ ≤ δ := by
  have hd := (norm_nonneg _).trans (ha 0)
  rw [reduced,Matrix.mul_apply]
  have he : ∑ l, δ * ((‖U l i‖^2 + ‖U l j‖^2)/2) = δ := by
    rw [← mul_sum,← sum_div,sum_add_distrib,col_norm hu,col_norm hu]
    ring
  apply le_trans _ he.le
  apply norm_sum_le_of_le
  intro l _
  rw [conjTranspose_apply,diagonal_mul,norm_mul,norm_star,norm_mul,mul_left_comm]
  apply mul_le_mul (ha l) _ (by positivity) hd
  nlinarith only [sq_nonneg (‖U l i‖-‖U l j‖)]

theorem reduced_form (h : Adapted a v U) (ha : ∀ i, ‖a i‖ ≤ δ) :
    Form (reduced a U) δ :=
  ⟨reduced_normal h.unit _,h.shape,reduced_small h.unit ha⟩

def colVec (U : Op n) (j : Idx n) : Register n := WithLp.toLp 2 fun i => U i j

theorem colVec_norm (hu : Uᴴ * U = 1) (j : Idx n) : ‖colVec U j‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [PiLp.norm_sq_eq_of_L2,one_pow]
  exact col_norm hu j

def label (a : Points n) (v : Register n) (p h : ℕ) : Register n :=
  WithLp.toLp 2 fun i => conj (a i) ^ p * a i ^ h * v i

theorem recover_label (H : Adapted a v U) (p h : ℕ) :
    ∑ j, chainOp (reduced a U) p h j 0 • ((‖v‖:ℂ) • colVec U j) = label a v p h := by
  have hh := (((diagonalize H.unit (star a)).pow_right p).mul_right
    ((diagonalize H.unit a).pow_right h)).eq
  rw [← reduced_star,diagonal_pow,diagonal_pow,diagonal_mul_diagonal] at hh
  ext i
  simp only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,colVec,label]
  have he := congrArg (fun M : Op n => M i 0) hh
  change (U * chainOp (reduced a U) p h) i 0 = (diagonal (fun l => (star a ^ p) l * (a ^ h) l) * U) i 0 at he
  rw [Matrix.mul_apply,diagonal_mul] at he
  simp only [Pi.pow_apply,Pi.star_apply,Complex.star_def] at he
  rw [← H.first i,mul_left_comm _ (‖v‖:ℂ),← mul_assoc _ _ (U i 0),mul_assoc (‖v‖:ℂ),
    ← he,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def sampled (a : Points n) (v : Register n) (D : Register n →ₗ[ℂ] E) (p h : ℕ) :=
  D (label a v p h)

theorem realize {A : Channel} (ha : ∀ i, ‖a i‖ ≤ δ) (hv : ‖v‖ ≤ 1)
    {D : Register n →ₗ[ℂ] E} (hD : ∀ w, ‖D w‖ ≤ ‖w‖) (h : Hits A (sampled a v D)) :
    Realized n δ A := by
  obtain ⟨U,H⟩ := exists_adapted a v
  let C (j : Idx n) := D ((‖v‖:ℂ) • colVec U j)
  refine ⟨E,inferInstance,inferInstance,reduced a U,C,reduced_form H ha,?_,?_⟩
  · intro j
    apply (hD _).trans
    rw [norm_smul,colVec_norm H.unit,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),mul_one]
    exact hv
  · have he : word C (reduced a U) = sampled a v D := by
      funext p j
      rw [sampled,← recover_label H,map_sum]
      simp only [word,view,C,map_smul]
    rw [he]
    exact h

end Mediation.Krylov
