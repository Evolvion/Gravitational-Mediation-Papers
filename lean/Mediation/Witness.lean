import Mediation.Binary
import Mathlib.Analysis.Matrix.PosDef

/-! Local decoding and the trusted two-qubit fidelity witness in Paper III.
Unnormalized outputs allow trace-decreasing branches and include zero states. -/

noncomputable section
namespace Mediation.Field
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 2200000
variable {α β γ δ : Type*}

def localMap (F : Sq α →ₗ[ℂ] Sq γ) (G : Sq β →ₗ[ℂ] Sq δ) (ρ : Pair α β) : Pair γ δ :=
  Matrix.of fun p q => G (Matrix.of fun b d =>
    F (Matrix.of fun a c => ρ (a,b) (c,d)) p.1 q.1) p.2 q.2

theorem local_preservation (F : Sq α →ₗ[ℂ] Sq γ) (G : Sq β →ₗ[ℂ] Sq δ)
    (hf : ∀ X, X.PosSemidef → (F X).PosSemidef)
    (hg : ∀ Y, Y.PosSemidef → (G Y).PosSemidef)
    {ρ : Pair α β} (hs : Separable ρ) : Separable (localMap F G ρ) := by
  obtain ⟨n,X,Y,hx,hy,hρ⟩ := hs
  refine ⟨n, fun i => F (X i), fun i => G (Y i), fun i => hf _ (hx i),
    fun i => hg _ (hy i), ?_⟩
  intro a b c d
  have sliceA (u v : β) :
      Matrix.of (fun r s => ρ (r,u) (s,v)) = ∑ i, Y i u v • X i := by
    ext r s
    simp only [Matrix.of_apply,hρ,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have sliceB : Matrix.of (fun u v =>
      F (Matrix.of fun r s => ρ (r,u) (s,v)) a c) = ∑ i, F (X i) a c • Y i := by
    ext u v
    simp only [Matrix.of_apply, sliceA, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  change G (Matrix.of fun u v => F (Matrix.of fun r s => ρ (r,u) (s,v)) a c) b d = _
  rw [sliceB,map_sum,Matrix.sum_apply]
  simp only [map_smul,Matrix.smul_apply,smul_eq_mul]

abbrev Bit := Fin 2

def excess (ρ : Pair Bit Bit) (phase : ℂ) : ℝ :=
  (phase * ρ (0,0) (1,1)).re - ((ρ (0,1) (0,1)).re + (ρ (1,0) (1,0)).re)/2

theorem off_diagonal {M : Sq Bit} (h : M.PosSemidef) :
    ‖M 0 1‖^2 ≤ (M 0 0).re * (M 1 1).re := by
  have hd := (Complex.nonneg_iff.mp h.det_nonneg).1
  have hz := (Complex.nonneg_iff.mp (h.diag_nonneg (i:=0))).2.symm
  rw [Matrix.det_fin_two,← h.isHermitian.apply 1 0,Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.sub_re,Complex.ofReal_re, Complex.mul_re,hz] at hd
  linarith

theorem product_bound {X Y : Sq Bit} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (z * (X 0 1 * Y 0 1)).re ≤ ((X 0 0 * Y 1 1).re + (X 1 1 * Y 0 0).re)/2 := by
  obtain ⟨a,ha⟩ := Complex.nonneg_iff.mp (hx.diag_nonneg (i:=0))
  obtain ⟨b,hb⟩ := Complex.nonneg_iff.mp (hx.diag_nonneg (i:=1))
  have c := (Complex.nonneg_iff.mp (hy.diag_nonneg (i:=0))).1
  have d := (Complex.nonneg_iff.mp (hy.diag_nonneg (i:=1))).1
  apply (Complex.re_le_norm _).trans
  rw [norm_mul, hz, one_mul, norm_mul, Complex.mul_re, Complex.mul_re, ← ha, ← hb,
    zero_mul,zero_mul,sub_zero,sub_zero]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  have h := mul_le_mul (off_diagonal hx) (off_diagonal hy) (sq_nonneg _) (mul_nonneg a b)
  linarith only [h, sq_nonneg ((X 0 0).re * (Y 1 1).re - (X 1 1).re * (Y 0 0).re)]

theorem no_excess {ρ : Pair Bit Bit} (hs : Separable ρ) {z : ℂ} (hz : ‖z‖ = 1) :
    excess ρ z ≤ 0 := by
  obtain ⟨n,X,Y,hx,hy,hw⟩ := hs
  rw [excess,hw,hw,hw, Finset.mul_sum, Complex.re_sum, Complex.re_sum, Complex.re_sum,
    ← Finset.sum_add_distrib, Finset.sum_div, sub_nonpos]
  exact Finset.sum_le_sum fun i _ => product_bound (hx i) (hy i) hz

theorem binary_no_excess {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {κ : Type*} [Fintype κ] [Fintype α] [Fintype β]
    (U : Bool → UnitaryOp E) (branch : α → Bool) (e : OrthonormalBasis κ ℂ E)
    {ω : Sq α} {σ : β → β → Module.End ℂ E} (hw : ω.PosSemidef)
    (hs : (blocks e σ).PosSemidef) (F : Sq α →ₗ[ℂ] Sq Bit) (G : Sq β →ₗ[ℂ] Sq Bit)
    (hf : ∀ X, X.PosSemidef → (F X).PosSemidef)
    (hg : ∀ Y, Y.PosSemidef → (G Y).PosSemidef) {z : ℂ} (hz : ‖z‖ = 1) :
    excess (localMap F G (reduced (fun a => U (branch a)) ω σ)) z ≤ 0 :=
  no_excess (local_preservation F G hf hg (binary_separable U branch e hw hs)) hz

end Mediation.Field
