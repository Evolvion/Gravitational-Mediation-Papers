import Mediation.RidgeReflection

/-! Exact response on each of the three active edges. Both signs and
both transfer orientations are retained. The fourth mode carries no
off-diagonal signal. -/

noncomputable section
namespace Mediation.Ridge
open scoped Matrix ComplexOrder ComplexConjugate Topology
open Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000


def response (ω t : ℝ) (A : Bool → Sq Four) (i j : Four) : ℝ :=
  (A false i i + A true i i - A false j j - A true j j +
  (V:ℂ)*rot (-ω) t * (A false j i - A true j i) +
  (V:ℂ)*rot ω t * (A false i j - A true i j)).re/4-1

theorem rot_neg (s t : ℝ) : rot (-s) t = conj (rot s t) := by
  simp only [rot,Complex.ofReal_neg,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  ring

theorem rot_swap (s t : ℝ) : rot s (-t) = rot (-s) t := by
  simp [rot]

theorem rot_cancel (s t : ℝ) : rot s t * conj (rot s t) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,rot_unit]
  norm_num

theorem aligned {ω x t : ℝ} {i j : Four}
    (he : align ω x j * conj (align ω x i) = rot ω t) (p q : ℝ) :
    response ω t (core ω x p q) i j =
      (house p q i i-house p q j j + V*(house p q i j-house p (-q) i j))/2-1 := by
  have he' : align ω x i * conj (align ω x j) = conj (rot ω t) := by
    rw [← he,map_mul,starRingEnd_self_apply,mul_comm]
  have hr : rot (-ω) t * (align ω x j * conj (align ω x i)) = 1 := by
    rw [he,rot_neg,mul_comm,rot_cancel]
  have hl : rot ω t * (align ω x i * conj (align ω x j)) = 1 := by
    rw [he',rot_cancel]
  let d := (house p q i j:ℂ) - (house p (-q) i j:ℂ)
  have he₁ : (V:ℂ)*rot (-ω) t * (core ω x p q false j i - core ω x p q true j i) = V*d := by
    simp only [core_entry,Bool.false_eq_true,ite_false,ite_true,
      (house_binary p q).1 j i,(house_binary p (-q)).1 j i]
    calc
      _ = (V:ℂ)*(rot (-ω) t * (align ω x j * conj (align ω x i)))*d := by unfold d; ring
      _ = _ := by rw [hr,mul_one]
  have he₂ : (V:ℂ)*rot ω t * (core ω x p q false i j - core ω x p q true i j) = V*d := by
    simp only [core_entry,Bool.false_eq_true,ite_false,ite_true]
    calc
      _ = (V:ℂ)*(rot ω t * (align ω x i * conj (align ω x j)))*d := by unfold d; ring
      _ = _ := by rw [hl,mul_one]
  rw [response,he₁,he₂]
  simp only [core_diag,d,Complex.add_re,Complex.sub_re,Complex.ofReal_re,← Complex.ofReal_sub,← Complex.ofReal_mul]
  ring

theorem edge_left (ω x p q : ℝ) :
    response ω (x-1) (core ω x p q) 0 1 = left p q := by
  have he : align ω x 1 * conj (align ω x 0) = rot ω (x-1) := by
    change 1 * conj (rot (-ω) (x-1)) = _
    rw [rot_neg,starRingEnd_self_apply,one_mul]
  rw [aligned he]
  simp [left,house,den]
  field_simp
  ring

theorem edge_mid (ω x p q : ℝ) :
    response ω x (core ω x p q) 1 2 = mid p q := by
  have he : align ω x 2 * conj (align ω x 1) = rot ω x := by
    change rot ω x * conj 1 = _
    rw [map_one,mul_one]
  rw [aligned he]
  simp [mid,house,den]
  field_simp
  ring

theorem edge_right (ω x p q : ℝ) :
    response ω (x+1) (core ω x p q) 2 3 = right p q := by
  unfold response
  simp only [core_diag]
  simp [core_entry,house,right]
  ring

end Mediation.Ridge
