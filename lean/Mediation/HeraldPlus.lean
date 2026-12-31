import Mediation.HeraldShape

/-! Appendix D, common positive-block multiplier. Rationalization at
the meeting point gives two explicit secant bounds on the auxiliary
square root, without a derivative estimate. -/

noncomputable section
namespace Mediation.Herald
open Real Mediation.Limits Set
set_option maxHeartbeats 2600000

def arc (b r : ℝ) := √(b*r*(2-b*r))
def offset (b r : ℝ) := arc b r - 1 + b*r
def center (b y z : ℝ) := charge b y + charge b z + (y-z)*arc b (y+z)
def plusTest (b B a c : ℝ) : Prop :=
  (B-charge b a-charge b c)^2 ≤ (a-c)^2 * (b*(a+c)*(2-b*(a+c)))

theorem arc_range {t r : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) (lo : 1/3 ≤ r) (hi : r ≤ 1) :
    0.146 ≤ beta t*r ∧ beta t*r ≤ 0.586 ∧ 1/2 ≤ arc (beta t) r ∧ arc (beta t) r ≤ 1 ∧
    arc (beta t) r ^ 2 = beta t*r*(2-beta t*r) := by
  obtain ⟨bl,bu⟩ := beta_range ht
  have v := mul_le_mul bl lo (by norm_num) (by linarith only [bl])
  have w := mul_le_mul bu hi (by linarith only [lo]) (by norm_num)
  have l : 1/4 ≤ beta t*r*(2-beta t*r) := by
    have e : 0 ≤ (beta t*r-0.146)*(1.854-beta t*r) :=
      mul_nonneg (by linarith only [v]) (by linarith only [w])
    linarith only [e]
  unfold arc
  exact ⟨by linarith only [v],by linarith only [w],
    le_sqrt_of_sq_le (by linarith only [l]),sqrt_le_iff.mpr ⟨by norm_num,
      by linarith only [sq_nonneg (1-beta t*r)]⟩,sq_sqrt (by linarith only [l])⟩

theorem arc_tangent {t r : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) (lo : 1/3 ≤ r) (hi : r ≤ 1) :
    arc (beta t) r ≤ √2/2 + beta t*r - w₀ := by
  obtain ⟨v,_,_,_,e⟩ := arc_range ht lo hi
  apply le_of_sq_le_sq _ (by linarith only [w_range,v,radicals])
  unfold w₀
  linarith only [e,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sq_nonneg (beta t*r-1+√2/2)]

theorem secant {t r : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) (lo : 1/3 ≤ r) (hi : r ≤ 1) :
    (r ≤ span t → 3*beta t*(r-span t) ≤ offset (beta t) r ∧ offset (beta t) r ≤ 0) ∧
    (span t ≤ r → 3/2*beta t*(r-span t) ≤ offset (beta t) r) := by
  obtain ⟨_,u,f,g,e⟩ := arc_range ht lo hi
  have bp : 0 ≤ beta t := by linarith only [beta_range ht]
  let D := arc (beta t) r + (1-beta t*r)
  let N := 2*(1-beta t*r+√2/2)
  have dp : 0 < D := by unfold D; linarith only [f,u]
  have dl : 3/2*D ≤ N := by unfold D N; linarith only [g,u,radicals]
  have du : N ≤ 3*D := by unfold D N; linarith only [f,u,radicals]
  have eq : offset (beta t) r*D = (beta t*r-w₀)*N := by
    unfold offset D N w₀
    linarith only [e,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  constructor
  · intro h
    have h' : beta t*r ≤ w₀ := (mul_le_mul_of_nonneg_left h bp).trans_eq (beta_span ht)
    constructor
    · apply le_of_mul_le_mul_right _ dp
      rw [eq,show 3*beta t*(r-span t) = 3*(beta t*r-w₀) by linarith only [beta_span ht]]
      linarith only [mul_le_mul_of_nonpos_left du (sub_nonpos.mpr h')]
    · apply nonpos_of_mul_nonpos_left _ dp
      rw [eq]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') (by linarith only [dl,dp])
  · intro h
    have h' : w₀ ≤ beta t*r := (beta_span ht).symm.trans_le (mul_le_mul_of_nonneg_left h bp)
    apply le_of_mul_le_mul_right _ dp
    rw [eq,show 3/2*beta t*(r-span t) = 3/2*(beta t*r-w₀) by linarith only [beta_span ht]]
    linarith only [mul_le_mul_of_nonneg_left dl (sub_nonneg.mpr h')]

theorem charge_mono {t a c : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2))
    (h : c ≤ a) (ha : a ≤ 2/3) : charge (beta t) c ≤ charge (beta t) a := by
  have e : beta t*(a+c) ≤ 1 := by
    have hh := beta_range ht
    nlinarith only [hh,h,ha]
  unfold charge
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr e)]

theorem plus_interval {t a c B : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) (ac : c ≤ a)
    (lo : 1/3 ≤ a+c) (hi : a+c ≤ 1) (h : span t ≤ a+c)
    (lower : 2*charge (beta t) c-(a-c)*offset (beta t) (a+c) ≤ B)
    (upper : B ≤ 2*charge (beta t) a) : plusTest (beta t) B a c := by
  have u := (secant ht lo hi).2 h
  have bp : 0 ≤ beta t := by linarith only [beta_range ht]
  have hp : 0 ≤ offset (beta t) (a+c) :=
    (mul_nonneg (by positivity) (sub_nonneg.mpr h)).trans u
  have up := upper.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ac) hp))
  unfold offset charge at lower up
  unfold plusTest charge
  rw [← (arc_range ht lo hi).2.2.2.2,← mul_pow]
  apply sq_le_sq'
  · linarith only [lower]
  · linarith only [up]

theorem three_plus {x y z t : ℝ} (p : Shape x y z t) :
    let b := beta t
    let B := center b y z
    plusTest b B y z ∧ plusTest b B x z ∧ plusTest b B x y := by
  obtain ⟨a,b,c,d,e⟩ := p.pair_sums
  have xz := a.trans (b.trans c)
  have yz := (b.trans c).trans (d.trans e)
  have bp : 0 ≤ beta t := by linarith only [beta_range p.ht]
  have k := (secant p.ht a yz).1 b
  have k' := (secant p.ht (xz.trans d) e).2 (c.trans d)
  have hi : center (beta t) y z ≤ 2*charge (beta t) x := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (charge_mono p.ht p.yx p.limits.1) (by norm_num : (0:ℝ) ≤ 2))
    have q := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr p.zy) k.2
    unfold center charge
    unfold offset at q
    linarith only [q]
  refine ⟨?_, plus_interval p.ht (p.zy.trans p.yx) xz (d.trans e) c ?_ hi,
    plus_interval p.ht p.yx (xz.trans d) e (c.trans d) ?_ hi⟩
  · dsimp only [plusTest,center]
    rw [← (arc_range p.ht a yz).2.2.2.2]
    exact le_of_eq (by ring)
  · have u := (secant p.ht xz (d.trans e)).2 c
    have v : 0 ≤ offset (beta t) (x+z) :=
      (mul_nonneg (by positivity) (sub_nonneg.mpr c)).trans u
    have ge := charge_mono p.ht p.zy (p.yx.trans p.limits.1)
    unfold center
    linarith only [ge,mul_nonneg (sub_nonneg.mpr (p.zy.trans p.yx)) v,
      mul_nonneg (sub_nonneg.mpr p.zy) (show 0 ≤ arc (beta t) (y+z) from sqrt_nonneg _)]
  · have ly := mul_le_mul_of_nonneg_left k.1 (sub_nonneg.mpr p.zy)
    have lx := mul_le_mul_of_nonneg_left k' (sub_nonneg.mpr p.yx)
    have bal := mul_le_mul_of_nonneg_left p.pair_balance bp
    unfold offset at ly lx ⊢
    unfold center charge
    linarith only [ly,lx,bal]

end Mediation.Herald
