import Mediation.RidgeQuadratic

/-! Ordinary finite Fourier amplitudes and their orthogonality.
The same construction produces the four-mode signal and the separate
tag used to resolve the fractional part of the momentum. -/

noncomputable section
namespace Mediation.Ridge
open scoped Matrix ComplexOrder ComplexConjugate Topology
open Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000

open Real Filter Set

def circle (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*(2*π*Complex.I))
def tag (n : ℕ) (x : ℝ) (i : Fin n) : ℂ := circle x ^ (i:ℕ) / (√(n:ℝ):ℂ)
def chip (x : ℝ) := tag 4 (x/4)
def clock {n : ℕ} (i : Fin n) : ℝ := ((i:ℕ):ℝ)/n

theorem circle_cont : Continuous circle := by unfold circle; fun_prop

theorem circle_norm (x : ℝ) : ‖circle x‖ = 1 := by
  rw [circle,show (x:ℂ)*(2*π*Complex.I) = ((x*(2*π):ℝ):ℂ)*Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem circle_zero : circle 0 = 1 := by simp [circle]

theorem circle_add (x y : ℝ) : circle (x+y) = circle x * circle y := by
  simp [circle,add_mul,Complex.exp_add]

theorem circle_period (x : ℝ) : circle (x+1) = circle x := by
  rw [circle_add]
  simp [circle,Complex.exp_two_pi_mul_I]

theorem circle_int_iff (x : ℝ) : circle x = 1 ↔ ∃ z : ℤ, x = z := by
  rw [circle,Complex.exp_eq_one_iff]
  have hn : (2*(π:ℂ)*Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  simp only [mul_left_inj' hn,← Complex.ofReal_intCast,Complex.ofReal_inj]

theorem circle_ne {x : ℝ} (ha : -1 < x) (hb : x < 1) (hx : x ≠ 0) : circle x ≠ 1 := by
  rw [Ne,circle_int_iff]
  rintro ⟨z,rfl⟩
  have ha' : -1 < z := by exact_mod_cast ha
  have hb' : z < 1 := by exact_mod_cast hb
  have hz : z = 0 := by omega
  exact hx (by simp [hz])

theorem circle_pow (x : ℝ) (n : ℕ) : circle x^n = circle (n*x) := by
  rw [circle,← Complex.exp_nat_mul,circle]
  push_cast
  ring_nf

theorem circle_conj (x : ℝ) : conj (circle x) = circle (-x) := by
  simp only [circle,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    Complex.ofReal_neg,map_ofNat]
  congr 1
  ring

theorem tag_period (n : ℕ) (x : ℝ) : tag n (x+1) = tag n x := by
  funext i
  rw [tag,tag,circle_period]

theorem tag_cont (n : ℕ) (i : Fin n) : Continuous fun t => tag n t i := by
  unfold tag circle
  fun_prop

theorem tag_ip {n : ℕ} (x y : ℝ) :
    ip (tag n x) (tag n y) = (∑ j ∈ Finset.range n, circle (y-x)^j) / n := by
  have hh : (√(n:ℝ):ℂ)^2 = n := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  rw [← Fin.sum_univ_eq_sum_range,Finset.sum_div]
  unfold ip dotProduct
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.star_apply,Complex.star_def,tag,map_div₀,map_pow,Complex.conj_ofReal,
    circle_conj]
  rw [div_mul_div_comm,← sq,hh,← mul_pow,← circle_add,neg_add_eq_sub]

theorem tag_unit {n : ℕ} (hn : 0 < n) (x : ℝ) : ip (tag n x) (tag n x) = 1 := by
  rw [tag_ip,sub_self,circle_zero]
  simp [hn.ne']

theorem tag_orth {n : ℕ} {x y : ℝ} (ha : -1 < y-x)
    (hb : y-x < 1) (hx : y-x ≠ 0) (hz : ∃ z : ℤ, n*(y-x) = z) :
    ip (tag n x) (tag n y) = 0 := by
  rw [tag_ip,geom_sum_eq (circle_ne ha hb hx),circle_pow,
    (circle_int_iff _).mpr hz,sub_self,zero_div,zero_div]

theorem shifted_tag {n : ℕ} (hn : 0 < n) (b : ℝ) (i j : Fin n) :
    ip (tag n ((b+(i:ℕ))/n)) (tag n ((b+(j:ℕ))/n)) = if i=j then 1 else 0 := by
  split
  · subst j
    exact tag_unit hn _
  next hij =>
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hi : ((i:ℕ):ℝ) < n := by exact_mod_cast i.isLt
    have hj : ((j:ℕ):ℝ) < n := by exact_mod_cast j.isLt
    have hne : ((i:ℕ):ℝ) ≠ ((j:ℕ):ℝ) := by
      exact_mod_cast (show i.val ≠ j.val from fun he => hij (Fin.ext he))
    apply tag_orth
    · rw [← sub_div,lt_div_iff₀ hn']
      linarith only [hi,Nat.cast_nonneg (α:=ℝ) j.val]
    · rw [← sub_div,div_lt_iff₀ hn']
      linarith only [hj,Nat.cast_nonneg (α:=ℝ) i.val]
    · rw [← sub_div,div_ne_zero_iff]
      exact ⟨by intro h; exact hne (by linarith),hn'.ne'⟩
    · refine ⟨(j:ℕ)-(i:ℕ),?_⟩
      rw [← sub_div,mul_div_cancel₀ _ hn'.ne']
      push_cast
      ring

theorem tag_grid {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    ip (tag n (clock i)) (tag n (clock j)) = if i=j then 1 else 0 := by
  simpa only [zero_add,clock] using shifted_tag hn 0 i j

end Mediation.Ridge
