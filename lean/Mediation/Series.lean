import Mediation.Secular

/-!
Rigorous infinite tails and fixed-point enclosures for Paper I's scalar sums.
The index k in the paper equals n+1 here. We round only once per summand.
-/
namespace Mediation.Series
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

def Q : ℕ := 10^18
def P (u l j n : ℕ) :=
  (n+1)^j * u^(2*(n+1)) * Q^2 / (l*Q^(2*(n+1)) - u*u^(2*(n+1)))
def subtotal (u l j : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => subtotal u l j n + P u l j n

noncomputable section

def term (u l : ℝ) (j n : ℕ) :=
  ((n:ℝ)+1)^j * u^(2*(n+1)) / (l-u*u^(2*(n+1)))

def total (u l : ℝ) (j : ℕ) := ∑' n : ℕ, term u l j n
def major (n : ℕ) := 17*((n:ℝ)+1)^2 * (0.74:ℝ)^(n+1)

theorem power_bound {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 0.86) (n : ℕ) :
    u^(2*(n+1)) ≤ (0.74:ℝ)^(n+1) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) _

theorem denom {u l : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 0.86)
    (h2 : 0.70 ≤ l) (n : ℕ) :
    1/17 ≤ l-u*u^(2*(n+1)) := by
  have hp := (power_bound h0 h1 n).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 1 ≤ n+1 by omega))
  rw [pow_one] at hp
  linarith only [h2, mul_le_mul h1 hp (by positivity) (by norm_num)]

theorem positive_den {u l : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 0.86)
    (h2 : 0.70 ≤ l) (n : ℕ) :
    0 < l-u*u^(2*(n+1)) := lt_of_lt_of_le (by norm_num) (denom h0 h1 h2 n)

theorem estimate {u l : ℝ} {j : ℕ} (h0 : 0 ≤ u) (h1 : u ≤ 0.86)
    (h2 : 0.70 ≤ l) (hj : j ≤ 2) (n : ℕ) :
    0 ≤ term u l j n ∧ term u l j n ≤ major n := by
  unfold term
  have hd := positive_den h0 h1 h2 n
  refine ⟨by positivity, (div_le_iff₀ hd).mpr ?_⟩
  have ht := mul_le_mul
    (pow_le_pow_right₀ (show 1 ≤ (n:ℝ)+1 by simp) hj)
    (power_bound h0 h1 n) (by positivity) (by positivity)
  have he := mul_le_mul_of_nonneg_left (denom h0 h1 h2 n)
    (show 0 ≤ major n by unfold major; positivity)
  unfold major at *
  linarith only [ht,he]

theorem major_ratio (n : ℕ) (hn : 144 ≤ n) :
    major (n+1) ≤ major n * (19/25) := by
  unfold major
  push_cast
  rw [pow_succ (0.74:ℝ) (n+1)]
  have he : 144 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : ((n:ℝ)+1+1)^2*0.74 ≤ (n+1:ℝ)^2*(19/25) := by
    nlinarith [sq_nonneg ((n:ℝ)-144)]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (0.74:ℝ)^(n+1) by positivity)]

theorem major_bound (n : ℕ) :
    major (n+144) ≤ major 144 * (19/25)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n+1+144=n+144+1 by omega, pow_succ,← mul_assoc]
    exact (major_ratio _ (by omega)).trans (mul_le_mul_of_nonneg_right ih (by norm_num))

theorem tail {u l : ℝ} {j : ℕ} (h0 : 0 ≤ u) (h1 : u ≤ 0.86)
    (h2 : 0.70 ≤ l) (hj : j ≤ 2) :
    HasSum (term u l j) (total u l j) ∧
    (∑ i ∈ Finset.range 144, term u l j i) ≤ total u l j ∧
    total u l j ≤ (∑ i ∈ Finset.range 144, term u l j i)+1/10^12 := by
  have hgeom := (hasSum_geometric_of_lt_one (r := (19/25:ℝ)) (by norm_num)
    (by norm_num)).mul_left (major 144)
  have hpos := fun n => (estimate h0 h1 h2 hj (n+144)).1
  have hbound := fun n => (estimate h0 h1 h2 hj (n+144)).2.trans (major_bound n)
  have ht := Summable.of_nonneg_of_le hpos hbound hgeom.summable
  have hleft := ht.hasSum.nonneg hpos
  have hright := hasSum_le hbound ht.hasSum hgeom
  have hf : Summable (term u l j) := (summable_nat_add_iff 144).mp ht
  have hs : major 144 * (1-(19/25))⁻¹ ≤ 1/10^12 := by norm_num [major]
  refine ⟨hf.hasSum, ?_⟩
  unfold total
  rw [← hf.sum_add_tsum_nat_add 144]
  exact ⟨le_add_of_nonneg_right hleft, add_le_add_right (hright.trans hs) _⟩

theorem monotone {u v l b : ℝ} (hu : 0 ≤ u) (hv : v ≤ 0.86)
    (hl : 0.70 ≤ l) (h : u ≤ v) (hb : l ≤ b) (j n : ℕ) :
    term u b j n ≤ term v l j n := by
  have h0 := hu.trans h
  have p := pow_le_pow_left₀ hu h (2*(n+1))
  apply div_le_div₀ (by positivity) _ (positive_den h0 hv hl n)
  · exact sub_le_sub hb (mul_le_mul h p (by positivity) h0)
  · exact mul_le_mul_of_nonneg_left p (by positivity)

def de (u : ℕ) := (u : ℝ) / (Q : ℝ)
theorem qpos : 0 < (Q : ℝ) := by norm_num [Q]
theorem de_nonneg (u : ℕ) : 0 ≤ de u := div_nonneg (by positivity) qpos.le

theorem floor_grid {u l : ℕ} (h1 : de u ≤ 0.86) (h2 : 0.70 ≤ de l)
    (j n : ℕ) :
    (P u l j n : ℝ) ≤ (Q:ℝ) * term (de u) (de l) j n ∧
    (Q:ℝ) * term (de u) (de l) j n ≤ (P u l j n : ℝ)+1 := by
  let m := 2*(n+1)
  let a := (n+1)^j * u^m * Q^2
  let b := l*Q^m-u*u^m
  have hp := qpos
  have hr : (u:ℝ)*u^m < (l:ℝ)*Q^m := by
    have hh := positive_den (de_nonneg u) h1 h2 n
    rw [sub_pos] at hh
    simp only [de,div_pow] at hh
    field_simp at hh
    rw [mul_comm _ (l:ℝ)] at hh
    exact hh
  have hn : u*u^m<l*Q^m := by exact_mod_cast hr
  have hb : 0 < b := Nat.sub_pos_of_lt hn
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have he : (Q:ℝ)*term (de u) (de l) j n = (a:ℝ)/b := by
    unfold term de
    rw [eq_div_iff hb'.ne']
    dsimp [b,a,m]
    rw [Nat.cast_sub hn.le]
    push_cast
    rw [div_pow]
    change (Q:ℝ)*(((n:ℝ)+1)^j*((u:ℝ)^m/(Q:ℝ)^m)/
      ((l:ℝ)/Q-(u:ℝ)/Q*((u:ℝ)^m/(Q:ℝ)^m)))*
      ((l:ℝ)*Q^m-(u:ℝ)*u^m) = ((n:ℝ)+1)^j*u^m*(Q:ℝ)^2
    have hz : 0 < (Q:ℝ)^m*l - (u:ℝ)^m*u := by linarith only [hr]
    field_simp [hz.ne']
  rw [he]
  refine ⟨Nat.cast_div_le, (div_le_iff₀ hb').mpr ?_⟩
  have hh : a < (a/b+1)*b := by rw [mul_comm]; exact Nat.lt_mul_div_succ a hb
  change (a:ℝ) ≤ ((↑(a/b):ℝ)+1)*b
  exact_mod_cast hh.le

theorem grid_sum {u l : ℕ} (h1 : de u ≤ 0.86) (h2 : 0.70 ≤ de l)
    (j m : ℕ) :
    (subtotal u l j m : ℝ) ≤ (Q:ℝ)*(∑ n ∈ Finset.range m, term (de u) (de l) j n) ∧
    (Q:ℝ)*(∑ n ∈ Finset.range m, term (de u) (de l) j n) ≤ (subtotal u l j m : ℝ)+m := by
  induction m with
  | zero => simp [subtotal]
  | succ m ih =>
    rw [subtotal,Finset.sum_range_succ,mul_add]
    push_cast
    obtain ⟨hl,hu⟩ := floor_grid h1 h2 j m
    constructor <;> linarith only [ih.1, ih.2,hl,hu]

theorem enclose {u l : ℝ} {a b d e j : ℕ} (hj : j ≤ 2)
    (h1 : de a ≤ u) (h2 : u ≤ de b) (h3 : de b ≤ 0.86)
    (h4 : 0.70 ≤ de d) (h5 : de d ≤ l) (h6 : l ≤ de e) :
    HasSum (term u l j) (total u l j) ∧
    de (subtotal a e j 144) ≤ total u l j ∧
    total u l j ≤ de (subtotal b d j 144+144)+1/10^12 := by
  have h0 := (de_nonneg a).trans h1
  obtain ⟨hm,hL,hU⟩ := tail h0 (h2.trans h3) (h4.trans h5) hj
  refine ⟨hm,?_,?_⟩
  · have hf := (grid_sum (h1.trans (h2.trans h3)) (h4.trans (h5.trans h6)) j 144).1
    unfold de
    rw [div_le_iff₀ qpos,mul_comm]
    refine hf.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hL) qpos.le)
    exact Finset.sum_le_sum (fun n _ =>
      monotone (de_nonneg a) (h2.trans h3) (h4.trans h5) h1 h6 j n)
  · have hf := (grid_sum h3 h4 j 144).2
    refine hU.trans (add_le_add_left ?_ _)
    apply le_trans (Finset.sum_le_sum (s := Finset.range 144)
      (fun n _ => monotone h0 h3 h4 h2 h5 j n))
    unfold de
    rw [le_div_iff₀ qpos,mul_comm]
    push_cast
    exact hf

end
end Mediation.Series
