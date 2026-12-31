import Mediation.KernelBoundary

/-! No full-span assumption is needed to test an actual list of branches.
Rebasing at a reference branch adds a diagonal unitary phase and makes
conditional positivity into ordinary matrix positivity. -/

noncomputable section
namespace Mediation.Kernel
open scoped Matrix ComplexOrder ComplexConjugate Topology
open Matrix Filter Finset
set_option maxHeartbeats 3200000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def differences (c : ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (if i=j then 1 else 0) - (if i=c then 1 else 0)

def shift (G : Matrix ι ι ℂ) (c : ι) := (differences c)ᴴ * G * differences c

theorem zero_sum (c : ι) (v : ι → ℂ) : ∑ i, (differences c *ᵥ v) i = 0 := by
  simp only [mulVec,dotProduct,differences,of_apply,sub_mul,sum_sub_distrib]
  rw [sum_comm (s := (univ : Finset ι)) (f := fun i j => (if i=c then (1:ℂ) else 0) * v j)]
  simp

theorem shift_entry (G : Matrix ι ι ℂ) (c i j : ι) :
    shift G c i j = G i j - G c j - G i c + G c c := by
  simp [shift,Matrix.mul_apply,differences,sub_mul,mul_sub,sum_sub_distrib,ite_mul,mul_ite]
  ring

theorem shift_positive {G : Matrix ι ι ℂ} (h : G.IsHermitian) (c : ι)
    (hq : ∀ u, ∑ i, u i = 0 → 0 ≤ quad G u) : (shift G c).PosSemidef := by
  have hh : (shift G c).IsHermitian := isHermitian_conjTranspose_mul_mul _ h
  apply (criterion hh).mpr
  intro u
  rw [shift,pullback]
  exact hq _ (zero_sum c u)

def phase (G : Matrix ι ι ℂ) (c : ι) (x : ℝ) (i : ι) :=
  Complex.exp ((x:ℂ)*(G i c-G c i)/2)

theorem rebase {G : Matrix ι ι ℂ} (h : G.IsHermitian) (c : ι) (x : ℝ) :
    gaussian G x = gaussian (shift G c) x ⊙ vecMulVec (phase G c x) (star (phase G c x)) := by
  have hc (i j : ι) : conj (G i j) = G j i := h.apply _ _
  ext i j
  simp only [gaussian,of_apply,hadamard_apply,vecMulVec,Pi.star_apply,Complex.star_def,
    centered,phase,← Complex.exp_conj,map_div₀,map_ofNat,map_mul,Complex.conj_ofReal,
    map_sub,hc,shift_entry,← Complex.exp_add]
  congr 1
  ring

/-- An exact criterion restricted to the affine span of the given branch
labels, including repeated labels and singular covariance matrices. -/
theorem conditional {G : Matrix ι ι ℂ} (h : G.IsHermitian) (c : ι) :
    (∀ u, ∑ i, u i = 0 → 0 ≤ quad G u) ↔
      ∀ t : ℝ, 0 ≤ t → (gaussian G t).PosSemidef := by
  constructor
  · intro hq t ht
    rw [rebase h c]
    exact (gaussian_positive (shift_positive h c hq) ht).hadamard
      (posSemidef_vecMulVec_self_star _)
  · intro hp u hu
    by_contra! hneg
    obtain ⟨t,ht,ht0⟩ := ((early_negative hu hneg).and self_mem_nhdsWithin).exists
    exact ht.not_ge (quad_nonneg (hp t (le_of_lt ht0)) u)

end Mediation.Kernel
