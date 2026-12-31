import Mediation.ThreeChoices

/-! A conservative coupling interval needs only the input moments. A
rational instance also verifies the existence of an entangled output
without any parameter or numerical certificate supplied by the caller. -/

noncomputable section
namespace Mediation.Probe
open scoped ComplexConjugate ComplexOrder Matrix
open Finset Matrix Mediation.Field
set_option maxHeartbeats 4400000

theorem norm_atom (i j : Label) (e : Entry) : ‖atom i j e‖ = 1 := by
  simp [atom,wave,ZMod.stdAddChar_apply]

theorem norm_term (i j : Label) (e : Entry) : ‖term i j e‖ ≤ 2 := by
  apply (norm_sub_le _ _).trans
  rw [norm_atom,norm_div]
  have h := norm_add_le (atom (i+j) 0 e) (atom 0 (i+j) e)
  rw [norm_atom,norm_atom] at h
  norm_num
  linarith

def budget (M : Moments) : ℝ := max 1 (∑ i, ∑ j, ‖M i j‖*2)

theorem exponent_bound (M : Moments) (e : Entry) : ‖exponent M e‖ ≤ budget M := by
  apply le_trans _ (le_max_right _ _)
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_term _ _ _) (norm_nonneg _)

def safe (M : Moments) := 3 * gap M / (2 * Real.sqrt 2 * budget M ^ 2)

theorem interval {M : Moments} (h : (covariance M).PosSemidef) (hab : M 2 0 = M 0 2)
    (hd : 0 < gap M) :
    0 < safe M ∧ ∀ x ∈ Set.Ioc 0 (safe M),
      (output M x).PosSemidef ∧ (output M x).trace = 1 ∧ ¬ Separable (output M x) ∧
      ∃ φ : ℂ, ‖φ‖ = 1 ∧ 0 < x*gap M/2 ∧ x*gap M/2 ≤ excess (output M x) φ := by
  have hb : 0 < budget M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc : 0 < 2 * Real.sqrt 2 * budget M ^ 2 := by positivity
  refine ⟨div_pos (by positivity) hc,?_⟩
  intro x hx
  apply entangled h hab hd hx.1 (fun e _ => exponent_bound M e)
  linarith only [(le_div_iff₀ hc).mp hx.2]

/-- Matched pair with local occupation 1/3 and real cross moment 2/3. -/
def exampleMoments : Moments :=
  ![![0,4/3,2/3,0], ![1/3,0,0,2/3], ![2/3,0,0,4/3], ![0,2/3,1/3,0]]

theorem example_positive : (covariance exampleMoments).PosSemidef := by
  let V : Matrix (Fin 2) (Fin 4) ℂ := Matrix.of ![![1,0,0,2],![0,2,1,0]]
  have h : covariance exampleMoments = ((1:ℝ)/3) • (Vᴴ * V) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [exampleMoments,covariance,V,Matrix.mul_apply,Fin.sum_univ_two,adj,
        Complex.real_smul,map_ofNat]
  rw [h]
  exact (posSemidef_conjTranspose_mul_self V).smul (by norm_num : (0:ℝ) ≤ 1/3)

theorem example_gap : gap exampleMoments = 1/3 := by
  norm_num [gap,exampleMoments]

theorem example_budget : budget exampleMoments = 12 := by
  norm_num [budget,exampleMoments,Fin.sum_univ_four]

theorem concrete_detection :
    (output exampleMoments (1/500)).PosSemidef ∧ (output exampleMoments (1/500)).trace = 1 ∧
    ¬ Separable (output exampleMoments (1/500)) ∧ ∃ φ : ℂ, ‖φ‖ = 1 ∧
      1/3000 ≤ excess (output exampleMoments (1/500)) φ := by
  have hd : 0 < gap exampleMoments := by rw [example_gap]; norm_num
  have hs : (1:ℝ)/500 ≤ safe exampleMoments := by
    rw [safe,example_gap,example_budget,le_div_iff₀ (by positivity)]
    have r : Real.sqrt 2 ≤ 3/2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith only [r]
  obtain ⟨hp,ht,hn,φ,hφ,_,he⟩ :=
    (interval example_positive (by rfl) hd).2 (1/500) ⟨by norm_num,hs⟩
  rw [example_gap] at he
  exact ⟨hp,ht,hn,φ,hφ,by linarith only [he]⟩

end Mediation.Probe
