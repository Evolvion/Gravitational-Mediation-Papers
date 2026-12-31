import Mediation.PolygonState

/-! Vacuum aliasing on regular polygons. Before order N−1, no term
reaches the single-excitation witness. At that order only the pure
powers from the smallest ring or rings survive. -/

noncomputable section
namespace Mediation.RingProbe
open Finset
set_option maxHeartbeats 2300000
variable {k l : ℕ}

def vacuum (B : ℂ) : Probe.Moments :=
  ![![0,1,0,0],![0,0,0,0],![0,0,0,B],![0,0,0,0]]

def points (k l : ℕ) (B : ℂ) : Entry k l → ℂ :=
  atom (-a k l) (a k l) + B • atom (-b k l) (b k l)

theorem vacuum_exponent (k l : ℕ) (B : ℂ) :
    exponent k l (vacuum B) = points k l B - (1+B) • (1 : Entry k l → ℂ) := by
  simp [exponent,Fin.sum_univ_four,mode,term,vacuum,points,atom_zero]
  funext e
  simp
  ring

theorem hits_one {j h : ℕ} (hh : h ≤ j+2) :
    -(h : Site j) = 1 ↔ h = j+2 := by
  rw [neg_eq_iff_eq_neg,← (ZMod.val_injective (j+3)).eq_iff,
    ZMod.val_natCast_of_lt (by omega),ZMod.val_neg_one]

theorem test_monomial (B : ℂ) {i j : ℕ} (hi : i ≤ k+2) (hj : j ≤ l+2) :
    test k l ((atom (-a k l) (a k l))^i * (B • atom (-b k l) (b k l))^j) =
    B^j * (-((if j=l+2 then 1 else 0) + (if i=k+2 then 1 else 0) -
      2*(if i=k+2 ∧ j=l+2 then 1 else 0))/2) := by
  rw [smul_pow,mul_smul_comm,map_smul,smul_eq_mul,atom_pow,atom_pow,atom_mul]
  have h : i • a k l + j • b k l = -(i • (-a k l) + j • (-b k l)) := by
    simp [add_comm]
  rw [h,test_diagonal]
  simp only [a,b,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst_neg,
    Prod.snd_neg,neg_zero,smul_zero,add_zero,zero_add]
  simp only [nsmul_eq_mul,mul_neg,mul_one,hits_one hi,hits_one hj]

theorem expansion (k l m : ℕ) (B : ℂ) :
    test k l (points k l B ^ m) =
      ∑ i ∈ range (m+1), m.choose i •
        test k l (atom (-a k l) (a k l) ^ i * (B • atom (-b k l) (b k l)) ^ (m-i)) := by
  rw [points,add_pow,map_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_comm _ (↑(m.choose i) : Entry k l → ℂ),← nsmul_eq_mul,map_nsmul]

theorem vacuum_silent (hkl : k ≤ l) (B : ℂ) {m : ℕ} (hm : m < k+2) :
    test k l (points k l B ^ m) = 0 := by
  rw [expansion]
  apply sum_eq_zero
  intro i hi
  rw [mem_range] at hi
  rw [test_monomial B (by omega) (by omega)]
  simp [show m-i ≠ l+2 by omega,show i ≠ k+2 by omega]

/-- First contribution from either local reset, before dividing by (N−1)!. -/
def penalty (k l : ℕ) (B : ℂ) : ℂ := -(1 + if k=l then B^(k+2) else 0)/2

theorem vacuum_leading (hkl : k ≤ l) (B : ℂ) :
    test k l (points k l B ^ (k+2)) = penalty k l B := by
  rw [expansion,sum_range_succ,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · rw [test_monomial B (by omega) (by omega),test_monomial B (by omega) (by omega)]
    simp [penalty]
    split <;> ring
  · intro i hi hn
    rw [mem_range] at hi
    rw [test_monomial B (by omega) (by omega)]
    simp [show k+2-i ≠ l+2 by omega,show i ≠ k+2 by omega]

end Mediation.RingProbe
