import Mediation.HeraldEvolve

/-! A rank-three diagonal Kraus representation of the exact bare
channel. The two middle basis vectors carry the same collective Z charge. -/

noncomputable section
namespace Mediation.Herald
open Mediation.Spin Matrix
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

def attenuation (d : ℝ) := Real.exp (-d/2)

def noise (d x : ℝ) : Fin 3 → ℝ :=
  let h := attenuation d
  ![if x=0 then 1 else h, if x=0 then 0 else Real.sqrt ((1-h^2)^2/2),
    x/2*Real.sqrt ((1-h^4)/2)]

theorem charge_cases (i : Basis) : totalZ i = 0 ∨ totalZ i = 2 ∨ totalZ i = -2 := by
  obtain ⟨i,j⟩ := i
  fin_cases i <;> fin_cases j <;> norm_num [totalZ,signZ]

theorem noise_gram {d : ℝ} (hd : 0 ≤ d) (i j : Basis) :
    ∑ k, noise d (totalZ i) k * noise d (totalZ j) k =
      Real.exp (-d * (totalZ i - totalZ j)^2 / 8) := by
  have ha : attenuation d ^ 4 = Real.exp (-(2*d)) := by
    rw [attenuation,← Real.exp_nat_mul]
    norm_num
    ring_nf
  have hb : attenuation d ^ 4 ≤ 1 := by rw [ha,Real.exp_le_one_iff]; linarith
  have p := Real.sq_sqrt (show 0 ≤ (1-(attenuation d)^2)^2/2 by positivity)
  have q := Real.sq_sqrt (show 0 ≤ (1-(attenuation d)^4)/2 by linarith)
  have one : Real.exp (-(d*4)/8) = attenuation d := by unfold attenuation; congr 1; ring
  have two : Real.exp (-(d*16)/8) = attenuation d ^ 4 := by rw [ha]; congr 1; ring
  norm_num at p q
  rcases charge_cases i with a|a|a <;> rcases charge_cases j with b|b|b <;>
    rw [a,b] <;> norm_num [noise,Fin.sum_univ_three,one,two] <;> nlinarith only [p,q]

def phaseFactor (d : ℝ) (i : Basis) : ℂ :=
  Complex.exp (-Complex.I/4 * (d:ℂ) * (parity i:ℂ))

def component (d : ℝ) (k : Fin 3) (i : Basis) :=
  phaseFactor d i * (noise d (totalZ i) k:ℂ)

theorem gram_exp {d : ℝ} (hd : 0 ≤ d) (i j : Basis) :
    ∑ k, component d k i * conj (component d k j) = Complex.exp (d * drift i j) := by
  have h := congrArg Complex.ofReal (noise_gram hd i j)
  rw [Complex.ofReal_sum] at h
  simp only [Complex.ofReal_mul] at h
  calc
    _ = phaseFactor d i * conj (phaseFactor d j) *
        ∑ k, (noise d (totalZ i) k:ℂ) * (noise d (totalZ j) k:ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [component,component,map_mul,Complex.conj_ofReal]
      ring
    _ = _ := by
      rw [h,phaseFactor,phaseFactor,← Complex.exp_conj,Complex.ofReal_exp,
        ← Complex.exp_add,← Complex.exp_add,drift]
      congr 1
      simp only [map_mul,map_div₀,map_neg,Complex.conj_I,Complex.conj_ofReal,map_ofNat]
      push_cast
      ring

def kraus (d : ℝ) (k : Fin 3) : Native := Matrix.diagonal (component d k)

theorem evolve_kraus {d : ℝ} (hd : 0 ≤ d) (ρ : Native) :
    evolve d ρ = ∑ k, conjugate (kraus d k) ρ := by
  ext i j
  rw [evolve,Matrix.of_apply,← gram_exp hd,Finset.sum_mul,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [conjugate,kraus,Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [Pi.star_apply,starRingEnd_apply]
  ring

theorem kraus_complete {d : ℝ} (hd : 0 ≤ d) :
    ∑ k, (kraus d k)ᴴ * kraus d k = 1 := by
  ext i j
  rw [Matrix.sum_apply]
  by_cases e : i = j
  · subst j
    have h := gram_exp hd i i
    simp only [drift,sub_self,mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_div,Complex.exp_zero] at h
    simpa [kraus,Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,mul_comm] using h
  simp [kraus,Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,e]

theorem evolve_pos {d : ℝ} (hd : 0 ≤ d) {ρ : Native} (h : ρ.PosSemidef) :
    (evolve d ρ).PosSemidef := by
  rw [evolve_kraus hd]
  exact Matrix.posSemidef_sum _ (fun k _ => h.mul_mul_conjTranspose_same _)

end Mediation.Herald
