import Mediation.Binary

/-! A finite shift register. A positive joint matrix is coupled to
commuting permutations and the register is traced out. This is the
finite-dimensional ingredient of the field approximation. -/

noncomputable section
namespace Mediation.Field
open scoped InnerProductSpace ComplexOrder
open Module
set_option maxHeartbeats 1300000
variable {α β κ : Type*} [Fintype κ]

/-- Pull two matrix indices along the corresponding shifts before the trace. -/
def permuted (s : α → Equiv.Perm κ) (ω : Sq α) (G : Pair β κ) : Pair α β :=
  Matrix.of fun p q => ω p.1 q.1 * ∑ i, G (p.2, s p.1 i) (q.2,s q.1 i)

theorem permuted_separable [Fintype α] [Fintype β]
    (s : α → Equiv.Perm κ) (hc : ∀ a c i, s a (s c i) = s c (s a i))
    {ω : Sq α} {G : Pair β κ} (hw : ω.PosSemidef) (hg : G.PosSemidef) :
    Separable (permuted s ω G) := by
  classical
  let E := EuclideanSpace ℂ κ
  let e : OrthonormalBasis κ ℂ E := EuclideanSpace.basisFun κ ℂ
  let V (a : α) := e.equiv e (s a)
  have he (a i) : V a (e i) = e (s a i) := e.equiv_apply_basis _ _ _
  have hv (a c) : Commute (op (V a)) (op (V c)) := by
    show op (V a) * op (V c) = op (V c) * op (V a)
    apply e.toBasis.ext
    intro i
    change V a (V c (e i)) = V c (V a (e i))
    rw [he,he,he,he,hc]
  let U a := (V a).symm
  let W := LinearIsometryEquiv.refl ℂ E
  have hu (a c) : Commute (op (relative W (U a))) (op (relative W (U c))) :=
    (inverse_commutes (inverse_commutes (hv a c)).symm).symm
  let σ (b d : β) : End ℂ E := Matrix.toLin e.toBasis e.toBasis
    (Matrix.of fun i j => G (b,i) (d,j))
  have hs (b d i j) : ⟪e i, σ b d (e j)⟫_ℂ = G (b,i) (d,j) := by
    unfold σ
    rw [← e.coe_toBasis,Matrix.toLin_self,e.coe_toBasis,inner_sum]
    simp [inner_smul_right,e.inner_eq_ite]
  have hb : blocks e σ = G := by
    ext ⟨b,i⟩ ⟨d,j⟩
    exact hs b d i j
  have hred : reduced U ω σ = permuted s ω G := by
    ext ⟨a,b⟩ ⟨c,d⟩
    rw [reduced,permuted,Matrix.of_apply,Matrix.of_apply,LinearMap.trace_eq_sum_inner _ e]
    apply congrArg (ω a c * ·)
    apply Finset.sum_congr rfl
    intro i _
    change ⟪e i,(V a).symm (σ b d (V c (e i)))⟫_ℂ = G (b, s a i) (d,s c i)
    rw [← (V a).inner_map_eq_flip,he,he,hs]
  rw [← hred]
  exact commuting_separable U W hu e hw (by rw [hb]; exact hg)

end Mediation.Field
