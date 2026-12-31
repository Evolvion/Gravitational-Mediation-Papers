import Mediation.HeraldReset

/-! Explicit product filters for a finite pulse. Every orthogonal
complex Pauli vector of positive square is similar to a positive
multiple of Z. Both the similarity and its inverse admit a common
strictly positive Kraus scaling, even for arbitrarily large boosts. -/

noncomputable section
namespace Mediation.Herald
open Mediation.Spin Matrix Filter Set Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 3200000

abbrev Local := Matrix (Fin 2) (Fin 2) ℂ

def pauli (z a b : ℂ) : Local := !![z,a;b,-z]
def localSpin (x u : Axis) : Local :=
  let v (i : Fin 3) : ℂ := x i + Complex.I*u i
  pauli (v 2) (v 0-Complex.I*v 1) (v 0+Complex.I*v 1)

def splitting (x u : Axis) := Real.sqrt (len x-len u)
def valid (F : Local) := (Fᴴ*F) ≤ 1

theorem bare_spin : localSpin bare 0 = !![1,0;0,-1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [localSpin,bare,pauli]

theorem eigenframe {z a b r : ℂ} (hr : r ≠ 0) (h : z^2+a*b=r^2) :
    ∃ F : Local, IsUnit F.det ∧ pauli z a b * F = r • (F * !![1,0;0,-1]) := by
  by_cases k : z+r=0
  · have u : z-r ≠ 0 := by
      intro e
      apply hr
      linear_combination k/2-e/2
    let F : Local := !![-a,z-r;z-r,b]
    refine ⟨F,?_,?_⟩
    · have d : F.det = 2*r*(z-r) := by
        simp [F,Matrix.det_fin_two]
        linear_combination -h
      rw [d]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hr) u)
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [F,pauli,Matrix.mul_apply,Fin.sum_univ_two] <;>
        first | ring1 | linear_combination h | linear_combination -h
  · let F : Local := !![z+r,-a;b,z+r]
    refine ⟨F,?_,?_⟩
    · have d : F.det = 2*r*(z+r) := by
        simp [F,Matrix.det_fin_two]
        linear_combination h
      rw [d]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hr) k)
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [F,pauli,Matrix.mul_apply,Fin.sum_univ_two] <;>
        first | ring1 | linear_combination h | linear_combination -h

theorem local_similarity {x u : Axis} (ho : ortho x u) (hg : len u < len x) :
    ∃ F : Local, IsUnit F.det ∧ localSpin x u * F = splitting x u • (F*localSpin bare 0) := by
  rw [bare_spin]
  let r := splitting x u
  have rp : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr hg)
  have hr : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr rp.ne'
  let v (i : Fin 3) : ℂ := x i + Complex.I*u i
  have e : (v 2)^2+(v 0-Complex.I*v 1)*(v 0+Complex.I*v 1)=(r:ℂ)^2 := by
    have q : r^2 = len x-len u := Real.sq_sqrt (sub_nonneg.mpr hg.le)
    rw [← Complex.ofReal_pow,q]
    simp only [ortho,Fin.sum_univ_three] at ho
    apply Complex.ext <;> simp [v,pow_two,Complex.mul_re,Complex.mul_im,len,Fin.sum_univ_three]
    · ring
    · linarith only [ho]
  obtain ⟨F,hF,k⟩ := eigenframe hr e
  rw [Complex.coe_smul] at k
  exact ⟨F,hF,k⟩

theorem scale_valid (F : Local) : ∀ᶠ r : ℝ in 𝓝 0, valid (r • F) := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self F).isHermitian
  let x := h.eigenvalues
  have small : ∀ᶠ r : ℝ in 𝓝 0, ∀ i, r^2*x i < 1 := by
    rw [eventually_all]
    intro i
    exact close_lt (f:=fun r : ℝ => r^2*x i) (by fun_prop) (by norm_num)
  filter_upwards [small] with r hr
  have p : ((1 : Local) - (↑(r^2):ℂ) • Matrix.diagonal (RCLike.ofReal ∘ x)).PosSemidef := by
    rw [← Matrix.diagonal_one,← Matrix.diagonal_smul,Matrix.diagonal_sub,
      Matrix.posSemidef_diagonal_iff]
    intro i
    apply sub_nonneg.mpr
    change (↑(r^2) : ℂ) * ↑(x i) ≤ 1
    rw [← Complex.ofReal_mul,← Complex.ofReal_one]
    exact RCLike.ofReal_le_ofReal.mpr (hr i).le
  have k := (Unitary.isUnit_coe (U:=h.eigenvectorUnitary)).posSemidef_star_right_conjugate_iff.mpr p
  rw [← Unitary.conjStarAlgAut_apply (S:=ℂ),map_sub,map_one,map_smul,Complex.coe_smul] at k
  rw [valid,Matrix.le_iff,Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,← sq,h.spectral_theorem]
  exact k

theorem scale_pair (F G : Local) {z : ℝ} (hz : 0 < z) :
    ∃ r : ℝ, 0 < r ∧ valid (r • F) ∧ valid (r • G) ∧ r^8*z ∈ Ioc (0:ℝ) 1 := by
  have p : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have e : ∀ᶠ r : ℝ in 𝓝 0, r^8*z < 1 :=
    close_lt (f:=fun r : ℝ => r^8*z) (by fun_prop) (by norm_num)
  obtain ⟨r,rp,h,k,q⟩ := (p.and (((scale_valid F).and ((scale_valid G).and e)).filter_mono
    nhdsWithin_le_nhds)).exists
  exact ⟨r,rp,h,k,by positivity,q.le⟩

end Mediation.Herald
