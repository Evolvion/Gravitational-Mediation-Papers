import Mediation.CompactProducts

/-! An actual finite positive product decomposition survives a limit.
In particular the output need not be redefined as "approximately
separable" when the discarded field is infinite-dimensional. -/

noncomputable section
namespace Mediation.Field
open scoped Kronecker ComplexOrder
open Matrix
set_option maxHeartbeats 1500000
variable {α β : Type*}

theorem separable_scale {ρ : Pair α β} (hs : Separable ρ)
    {t : ℝ} (ht : 0 ≤ t) : Separable (t • ρ) := by
  obtain ⟨n,X,Y,hx,hy,hρ⟩ := hs
  refine ⟨n, fun i => t • X i,Y,fun i => (hx i).smul ht,hy,?_⟩
  intro a b c d
  simp only [Matrix.smul_apply,hρ,Finset.smul_sum,smul_mul_assoc]

theorem separable_add {ρ σ : Pair α β} (hr : Separable ρ) (hs : Separable σ) :
    Separable (ρ + σ) := by
  obtain ⟨n,X,Y,hx,hy,hρ⟩ := hr
  obtain ⟨m,U,V,hu,hv,hσ⟩ := hs
  refine ⟨n+m,Fin.append X U,Fin.append Y V,?_,?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left j => rw [Fin.append_left]; exact hx _
    | right j => rw [Fin.append_right]; exact hu _
  · intro i
    cases i using Fin.addCases with
    | left j => rw [Fin.append_left]; exact hy _
    | right j => rw [Fin.append_right]; exact hv _
  · intro a b c d
    rw [Matrix.add_apply,hρ,hσ,Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]

theorem convex_separable : Convex ℝ {ρ : Pair α β | Separable ρ} := by
  intro ρ hρ σ hσ a b ha hb _
  exact separable_add (separable_scale hρ ha) (separable_scale hσ hb)

variable [Fintype α] [Fintype β]

theorem hull_separable {ρ : Pair α β} (h : ρ ∈ productHull α β) : Separable ρ := by
  apply convexHull_min _ (convex_separable (α:=α) (β:=β)) h
  rintro _ ⟨⟨X,Y⟩,hp,rfl⟩
  refine ⟨1,fun _ => X,fun _ => Y,fun _ => hp.1.1,fun _ => hp.2.1,?_⟩
  intro a b c d
  simp

theorem normalize_pos {X : Sq α} (hp : X.PosSemidef) :
    (X.trace.re)⁻¹ • X ∈ subdensity α ∧ X.trace.re • ((X.trace.re)⁻¹ • X) = X := by
  have hn := (Complex.nonneg_iff.mp hp.trace_nonneg).1
  rcases hn.eq_or_lt with hz | ht
  · have he : X = 0 := hp.trace_eq_zero_iff.mp
      (Complex.ext hz.symm (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm)
    simp [he, subdensity, Matrix.PosSemidef.zero]
  refine ⟨⟨hp.smul (inv_nonneg.mpr ht.le),?_⟩,smul_inv_smul₀ ht.ne' X⟩
  rw [Matrix.trace_smul,Complex.smul_re,smul_eq_mul,inv_mul_cancel₀ ht.ne']

theorem trace_decomposition {ρ : Pair α β} (h : Separable ρ) :
    0 ≤ ρ.trace.re ∧ ∃ x ∈ productHull α β, ρ = ρ.trace.re • x := by
  obtain ⟨n,X,Y,hx,hy,he⟩ := h
  have eq : ρ = ∑ i, X i ⊗ₖ Y i := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [he,Matrix.sum_apply,Matrix.kronecker_apply]
  have hp : ρ.PosSemidef := eq.symm ▸ Matrix.posSemidef_sum _ fun i _ =>
    (hx i).kronecker (hy i)
  have hn := Complex.nonneg_iff.mp hp.trace_nonneg
  refine ⟨hn.1,?_⟩
  rcases hn.1.eq_or_lt with hz | ht
  · have hzero := hp.trace_eq_zero_iff.mp (Complex.ext hz.symm hn.2.symm)
    refine ⟨0, subset_convexHull ℝ _ ?_, by simp [hzero]⟩
    refine ⟨(0,0),?_,?_⟩
    · simp [subdensity,Matrix.PosSemidef.zero]
    · simp
  let w (i : Fin n) := (X i).trace.re * (Y i).trace.re
  have hw (i) : 0 ≤ w i := mul_nonneg (Complex.nonneg_iff.mp (hx i).trace_nonneg).1
    (Complex.nonneg_iff.mp (hy i).trace_nonneg).1
  have hsum : ∑ i, w i = ρ.trace.re := by
    rw [eq,Matrix.trace_sum,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.trace_kronecker,Complex.mul_re,← (Complex.nonneg_iff.mp (hx i).trace_nonneg).2,
      zero_mul, sub_zero]
  let Z (i : Fin n) := (((X i).trace.re)⁻¹ • X i) ⊗ₖ (((Y i).trace.re)⁻¹ • Y i)
  have hz (i) : Z i ∈ productHull α β :=
    subset_convexHull ℝ _ ⟨(_, _), ⟨(normalize_pos (hx i)).1,(normalize_pos (hy i)).1⟩,rfl⟩
  refine ⟨∑ i, (w i / ρ.trace.re) • Z i, ?_, ?_⟩
  · exact (convex_convexHull ℝ _).sum_mem (fun i _ => div_nonneg (hw i) ht.le)
      (by rw [← Finset.sum_div,hsum,div_self ht.ne']) (fun i _ => hz i)
  rw [Finset.smul_sum]
  conv_lhs => rw [eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul,mul_div_cancel₀ _ ht.ne']
  unfold w Z
  rw [mul_smul,← Matrix.kronecker_smul,← Matrix.smul_kronecker,
    (normalize_pos (hx i)).2,(normalize_pos (hy i)).2]

theorem closed_separable : IsClosed {ρ : Pair α β | Separable ρ} := by
  let K := productHull α β
  let : CompactSpace K := isCompact_iff_compactSpace.mp (compact_products α β)
  let t (p : Pair α β × K) := p.1.trace.re
  have hc : Continuous t := Complex.continuous_re.comp continuous_fst.matrix_trace
  have eq : {ρ : Pair α β | Separable ρ} =
      Prod.fst '' {p : Pair α β × K | 0 ≤ t p ∧ p.1 = t p • p.2.val} := by
    ext ρ
    constructor
    · intro h
      obtain ⟨ht,x,hx,he⟩ := trace_decomposition h
      exact ⟨(ρ,⟨x,hx⟩),⟨ht,he⟩,rfl⟩
    · rintro ⟨⟨σ,x⟩,⟨ht,he⟩,rfl⟩
      exact he.symm ▸ separable_scale (hull_separable x.property) ht
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _
    ((isClosed_le continuous_const hc).inter
      (isClosed_eq continuous_fst (hc.smul (continuous_subtype_val.comp continuous_snd))))

end Mediation.Field
