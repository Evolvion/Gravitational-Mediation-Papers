import Mediation.HeraldPlus

/-! Appendix D, comparison of the three minus blocks. Differences of
squares compare the two factors directly. No differentiability or strict
ordering of triplet coordinates is required. -/

noncomputable section
namespace Mediation.Herald
open Real Set
set_option maxHeartbeats 2600000

def minusTest (t L B a : ℝ) : Prop :=
  L^2*(den t - charge (beta t) a + B)^2 ≤
    (L^2*(1-beta t*a)^2-(den t)^2)*(L^2-a^2)

def edge (t L a : ℝ) := √(L^2*(1-beta t*a)^2-(den t)^2)
def side (L a : ℝ) := √(L^2-a^2)

theorem weight_bound {t L a : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) (hl : 1.85 ≤ L)
    (hu : a ≤ 2/3) : 1 ≤ L*(1-beta t*a) := by
  have b : 0 ≤ beta t := by linarith only [beta_range ht]
  have ba : 0.6 ≤ 1-beta t*a := by
    linarith only [mul_le_mul_of_nonneg_left hu b,beta_range ht]
  linarith only [mul_le_mul hl ba (by norm_num) (by linarith only [hl])]

theorem charge_bounds {t a : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) (hp : 0 ≤ a)
    (hu : a ≤ 2/3) : 0 ≤ charge (beta t) a ∧ charge (beta t) a ≤ den t := by
  obtain ⟨l,u⟩ := beta_range ht
  have bp : 0 ≤ beta t := by linarith
  have p := mul_le_mul_of_nonneg_left hu bp
  have d : 2/3 ≤ den t := by
    unfold den
    linarith only [mul_le_mul_of_nonneg_left (energy_range ht).2 bp,u]
  unfold charge
  exact ⟨mul_nonneg hp (by linarith),by linarith only [hu,d,mul_nonneg bp (sq_nonneg a)]⟩

theorem center_nonneg {x y z t : ℝ} (p : Shape x y z t) : 0 ≤ center (beta t) y z := by
  have hy := (charge_bounds p.ht p.limits.2.2.1 (p.yx.trans p.limits.1)).1
  have hz := (charge_bounds p.ht p.z0 (p.zy.trans (p.yx.trans p.limits.1))).1
  exact add_nonneg (add_nonneg hy hz) (mul_nonneg (sub_nonneg.mpr p.zy) (sqrt_nonneg _))

theorem edge_data {t L a : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) (hl : 1.85 ≤ L)
    (ha : 0 ≤ a) (hu : a ≤ 2/3) :
    edge t L a ^ 2 = L^2*(1-beta t*a)^2-(den t)^2 ∧ edge t L a ≤ L*(1-beta t*a) ∧
    side L a ^ 2 = L^2-a^2 ∧ 1.7 ≤ side L a := by
  have w := weight_bound ht hl hu
  have d := den_range ht
  have e : (den t)^2 ≤ L^2*(1-beta t*a)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ d.1.le (d.2.trans w) 2
  have v : (1.7:ℝ)^2 ≤ L^2-a^2 := by nlinarith only [hl,ha,hu]
  unfold edge side
  refine ⟨sq_sqrt (sub_nonneg.mpr e), sqrt_le_iff.mpr ⟨by linarith only [w],?_⟩,
    sq_sqrt (by linarith only [v]),le_sqrt_of_sq_le v⟩
  rw [mul_pow]
  exact sub_le_self _ (sq_nonneg _)

theorem edge_comparison {t L a x : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) (hl : 1.85 ≤ L)
    (ha : 0 ≤ a) (h : a ≤ x) (hu : x ≤ 2/3) :
    edge t L x + L*beta t*(x-a) ≤ edge t L a := by
  obtain ⟨e,w,_⟩ := edge_data ht hl (ha.trans h) hu
  have g := (edge_data ht hl ha (h.trans hu)).1
  have lp : 0 ≤ L := by linarith only [hl]
  have bp : 0 ≤ beta t := by linarith only [beta_range ht]
  have k := mul_le_mul_of_nonneg_right w (mul_nonneg (mul_nonneg lp bp) (sub_nonneg.mpr h))
  apply le_of_sq_le_sq _ (show 0 ≤ edge t L a from sqrt_nonneg _)
  rw [add_sq,e,g]
  linarith only [k]

theorem minus_comparison {t L B a x : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) (hl : 1.85 ≤ L)
    (hb : 0 ≤ B) (ha : 0 ≤ a) (h : a ≤ x) (hu : x ≤ 2/3) (span_le : span t ≤ x+a)
    (ok : minusTest t L B x) : minusTest t L B a := by
  obtain ⟨e,_,v,w⟩ := edge_data ht hl (ha.trans h) hu
  obtain ⟨e',_,v',_⟩ := edge_data ht hl ha (h.trans hu)
  have lp : 0 ≤ L := by linarith only [hl]
  have bp : 0 ≤ beta t := by linarith only [beta_range ht]
  have yp : 0 ≤ side L x := by linarith only [w]
  have base : L*(den t-charge (beta t) x+B) ≤ edge t L x*side L x := by
    apply le_of_sq_le_sq _ (mul_nonneg (show 0 ≤ edge t L x from sqrt_nonneg _) yp)
    rw [mul_pow,mul_pow,e,v]
    exact ok
  have h1 : 1 ≤ beta t*side L x + beta t*(x+a) := by
    linarith only [mul_le_mul_of_nonneg_left w bp,mul_le_mul_of_nonneg_left span_le bp,
      beta_span ht,beta_range ht,w_range]
  have sx : side L x ≤ side L a := by
    apply sqrt_le_sqrt
    exact sub_le_sub_left (pow_le_pow_left₀ ha h 2) _
  have s := mul_le_mul (edge_comparison ht hl ha h hu) sx yp
    (show 0 ≤ edge t L a from sqrt_nonneg _)
  have d := mul_le_mul_of_nonneg_left h1 (mul_nonneg lp (sub_nonneg.mpr h))
  have g : L*(den t-charge (beta t) a+B) ≤ edge t L a*side L a := by
    unfold charge at base ⊢
    linarith only [base,s,d]
  have nonneg := mul_nonneg lp (add_nonneg
    (sub_nonneg.mpr (charge_bounds ht ha (h.trans hu)).2) hb)
  have q := pow_le_pow_left₀ nonneg g 2
  rw [mul_pow,mul_pow,e',v'] at q
  exact q

/-- The squared determinant condition only becomes easier as Λ² grows. -/
theorem minus_increase {k d x u A C : ℝ} (ha : 0 < A) (hc : A ≤ C)
    (hx : x^2 ≤ A) (h : 0 ≤ A*k^2-d^2)
    (small : A*u^2 ≤ (A*k^2-d^2)*(A-x^2)) :
    C*u^2 ≤ (C*k^2-d^2)*(C-x^2) := by
  have e : 0 ≤ A*C*k^2 - x^2*d^2 := by
    have d1 := mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg k)
    have d2 := mul_le_mul_of_nonneg_left (show d^2 ≤ C*k^2 by linarith only [d1,h]) ha.le
    linarith only [d2,mul_le_mul_of_nonneg_right hx (sq_nonneg d)]
  apply le_of_mul_le_mul_left _ ha
  linarith only [mul_le_mul_of_nonneg_left small (ha.le.trans hc),mul_nonneg (sub_nonneg.mpr hc) e]

end Mediation.Herald
