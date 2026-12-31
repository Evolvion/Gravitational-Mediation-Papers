import Mediation.ScalarChannel

/-! Exact onset in the finite scalar model. A single uniform product input
detects every failure for nonconstant lists. The converse concerns PPT
preservation. LOCC closure and general separability require other arguments. -/

noncomputable section
namespace Mediation.Scalar
open scoped Matrix ComplexOrder ComplexConjugate Topology
open Matrix Filter Finset Mediation.Kernel Mediation.Field
set_option maxHeartbeats 4200000
variable {α β : Type*} [Fintype α] [Fintype β]

theorem spans_coords {x : α → ℝ} {y : β → ℝ}
    {i j : α} {k l : β} (hx : x i ≠ x j) (hy : y k ≠ y l) : spans (coords x y) := by
  classical
  intro z
  let r := z 0 / ((x i:ℂ)-x j)
  let s := z 1 / ((y k:ℂ)-y l)
  let u (p : α × β) := (if p=(i,l) then r else 0) + (if p=(j,k) then s else 0)
    - (if p=(j,l) then r+s else 0)
  have ex : ((x i:ℂ)-x j)*r = z 0 := mul_div_cancel₀ _ (sub_ne_zero.mpr (by exact_mod_cast hx))
  have ey : ((y k:ℂ)-y l)*s = z 1 := mul_div_cancel₀ _ (sub_ne_zero.mpr (by exact_mod_cast hy))
  refine ⟨u,by simp [u,sum_add_distrib,sum_sub_distrib],?_⟩
  ext m
  fin_cases m <;> simp [mulVec,dotProduct,coords,u,mul_add,mul_sub,mul_ite,
    sum_add_distrib,sum_sub_distrib]
  · linear_combination ex
  · linear_combination ey

theorem uniform_test (a b g v : ℝ) (x : α → ℝ) (y : β → ℝ) (t : ℝ) (u : α × β → ℂ) :
    quad (transposeB (evolve a b g v x y t (uniform α β))) u =
      scale α β * quad (gaussian (gram a b g v x y) t) u := by
  rw [transpose_identity,quad_sum,quad_sum]
  have h (G : Pair α β) (i j : α × β) :
      conj (u i) * (G ⊙ transposeB (uniform α β)) i j * u j =
      (scale α β : ℂ) * (conj (u i) * G i j * u j) := by
    simp only [transposeB,uniform,of_apply,hadamard_apply]
    ring
  simp only [h,← mul_sum,Complex.re_ofReal_mul]

/-- Every sufficiently short exposure gives a genuine density matrix with
negative partial transpose from the same separable input. -/
theorem entangling {a b g v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : g^2 ≤ a*b)
    (bad : a*b < g^2+v^2) {x : α → ℝ} {y : β → ℝ}
    {i j : α} {k l : β} (hx : x i ≠ x j) (hy : y k ≠ y l) :
    Separable (uniform α β) ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      let ρ := evolve a b g v x y t (uniform α β)
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ ¬ (transposeB ρ).PosSemidef ∧ ¬ Separable ρ := by
  let : Nonempty α := ⟨i⟩
  let : Nonempty β := ⟨k⟩
  have hn : ¬ (block a b g v).PosSemidef := mt (scalar_test ha hb g v).mp bad.not_ge
  obtain ⟨u,_,hu⟩ := onset (hermitian a b g v) hn (spans_coords hx hy)
  have hc : 0 < scale α β := by unfold scale; positivity
  refine ⟨uniform_product,?_⟩
  filter_upwards [hu,self_mem_nhdsWithin] with t ht ht0
  have neg : ¬ (transposeB (evolve a b g v x y t (uniform α β))).PosSemidef := by
    intro hp
    have hh := quad_nonneg hp u
    rw [uniform_test] at hh
    exact (mul_neg_of_pos_of_neg hc ht).not_ge hh
  exact ⟨positive ha hb hg v x y (le_of_lt ht0) uniform_state.1,
    by rw [trace_fixed,uniform_state.2],neg,fun hs => neg (ppt hs)⟩

theorem boundary {a b g v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : g^2 ≤ a*b)
    {x : α → ℝ} {y : β → ℝ} {i j : α} {k l : β} (hx : x i ≠ x j) (hy : y k ≠ y l) :
    g^2+v^2 ≤ a*b ↔ ∀ (t : ℝ), 0 ≤ t → ∀ ρ : Pair α β, Separable ρ →
      (transposeB (evolve a b g v x y t ρ)).PosSemidef := by
  refine ⟨fun hs _ ht _ hρ => preserves_ppt ha hb hs x y ht (ppt hρ),?_⟩
  intro h
  by_contra! hbad
  obtain ⟨h0,ht⟩ := entangling ha hb hg hbad hx hy
  obtain ⟨t,⟨_,_,hn,_⟩,hp⟩ := (ht.and self_mem_nhdsWithin).exists
  exact hn (h t (le_of_lt hp) _ h0)

/-- Diósi–Penrose specialization, with the equality case on the PPT side. -/
theorem dp_boundary {a b g κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hg : g^2 ≤ a*b)
    (hk : g^2 = κ^2*(a*b)) {x : α → ℝ} {y : β → ℝ} {i j : α} {k l : β}
    (hx : x i ≠ x j) (hy : y k ≠ y l) :
    κ^2 ≤ 1/2 ↔ ∀ (t : ℝ), 0 ≤ t → ∀ ρ : Pair α β, Separable ρ →
      (transposeB (evolve a b g g x y t ρ)).PosSemidef := by
  rw [← boundary ha.le hb.le hg hx hy, ← Geometry.normalized_dp ha hb hk,
    Geometry.criterion ha.le hb.le,neg_sq]

end Mediation.Scalar
