import Mediation.RidgeInteger
import Mediation.BellTools

/-! Error bounds for the integer Gaussian samples and the visibility.
The compressed variable is t = p/K. We use its unnormalised density.
All normalisation constants cancel in the violation test. -/

noncomputable section
namespace Mediation.Ridge
open Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500

def h : ℝ := 9.89
def u : ℝ := 0.14798844
def v : ℝ := (rate:ℝ) / scale
def V : ℝ := exp (-(u*h))
def δ : ℝ := 1 / (2*(step:ℝ))
def g (x : ℝ) := exp (-h*x^2)
def adjust (x : ℝ) := 1+(2*h*x^2-1)*h/(12*step^2)
def unit (j : ℕ) := (j:ℝ)/base
def one : ℝ := exp (-h*δ^2)

theorem rate_bounds : 0 ≤ v ∧ v ≤ V ∧ V ≤ 1 := by
  let a := -(u*h)/2
  have H := (abs_le.mp (exp_bound (x:=a) (by norm_num [a,u,h]) (n:=17) (by decide))).1
  norm_num [a,u,h,Finset.sum_range_succ,Nat.factorial] at H
  have hc : 0.4810409699944 ≤ exp a := by
    norm_num [a,u,h]
    linarith only [H]
  refine ⟨by norm_num [v,rate,scale],?_,exp_le_one_iff.mpr (by norm_num [u,h])⟩
  rw [V,show -(u*h) = a+a by unfold a; ring,exp_add]
  norm_num [v,rate,scale]
  nlinarith only [hc]

theorem root_bounds : unit root ≤ one ∧ one ≤ unit root + unit 1 := by
  have H := abs_le.mp (exp_bound (x:=-h*δ^2) (by norm_num [h,δ,step]) (n:=5) (by decide))
  norm_num [h,δ,step,Finset.sum_range_succ,Nat.factorial] at H
  norm_num [unit,root,base,one,h,δ,step]
  constructor <;> linarith only [H]

theorem floor_bounds (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b:ℕ):ℝ) + 1 := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  refine ⟨Nat.cast_div_le,(div_le_iff₀ hp).mpr ?_⟩
  rw [mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le

theorem floor_unit (a : ℕ) {b : ℕ} (hb : 0 < b) :
    unit (a/b) ≤ unit a/b ∧ unit a/b ≤ unit (a/b) + unit 1 := by
  have h0 := floor_bounds a hb
  unfold unit
  rw [div_right_comm, ← add_div,Nat.cast_one]
  exact ⟨div_le_div_of_nonneg_right h0.1 (by positivity),
    div_le_div_of_nonneg_right h0.2 (by positivity)⟩

private theorem product {x y l r a b : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hx : x ≤ 1) (hy : y ≤ 1)
    (h₁ : l ≤ x ∧ x ≤ l+a) (h₂ : r ≤ y ∧ y ≤ r+b) :
    l*r ≤ x*y ∧ x*y ≤ l*r + (a+b) := by
  refine ⟨mul_le_mul h₁.1 h₂.1 hr (hl.trans h₁.1),?_⟩
  linarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr h₁.1) (sub_nonneg.mpr hy),
    mul_nonneg (sub_nonneg.mpr h₂.1) (sub_nonneg.mpr (h₁.1.trans hx))]

theorem power_bounds (n j : ℕ) (hj : j < 2^n) :
    unit (powLow n j) ≤ one^j ∧ one^j ≤ unit (powLow n j) + (2^n-1)*2*unit 1 := by
  have hup : one ≤ 1 := exp_le_one_iff.mpr (by unfold h; nlinarith [sq_nonneg δ])
  have hlo : 0 ≤ one := (exp_pos _).le
  have hu : 0 ≤ unit 1 := by unfold unit; positivity
  induction n generalizing j with
  | zero =>
    have : j = 0 := by norm_num at hj; omega
    norm_num [this,powLow,unit,base]
  | succ n ih =>
    rw [pow_succ] at hj
    have hh := ih (j/2) (by omega)
    let k := powLow n (j/2)
    have h0 : 0 ≤ unit k := by unfold unit; positivity
    have h1 : one^(j/2) ≤ 1 := pow_le_one₀ hlo hup
    have h2 := product h0 h0 h1 h1 hh hh
    have hp : 0 < base := by norm_num [base]
    rw [powLow]
    split
    · have eq : one^j = one^(j/2)*one^(j/2) := by rw [← pow_add]; congr 1; omega
      have h3 := floor_unit (k*k) hp
      rw [show unit (k*k)/base = unit k*unit k by
        unfold unit; rw [Nat.cast_mul]; ring] at h3
      rw [eq,pow_succ]
      change unit (k*k/base) ≤ _ ∧ _ ≤ unit (k*k/base) + _
      constructor <;> linarith only [h2,h3,hu]
    · have eq : one^j = one^(j/2)*one^(j/2)*one := by
        rw [← pow_add,← pow_succ]; congr 1; omega
      have h3 := product (mul_nonneg h0 h0) (by unfold unit; positivity)
        ((mul_le_mul_of_nonneg_right h1 (pow_nonneg hlo _)).trans (by rw [one_mul]; exact h1)) hup h2 root_bounds
      have h4 := floor_unit (k*k*root) (Nat.mul_pos hp hp)
      rw [show unit (k*k*root)/((base*base:ℕ):ℝ) = unit k*unit k*unit root by
        unfold unit; push_cast; ring] at h4
      rw [eq,pow_succ]
      change unit (k*k*root/(base*base)) ≤ _ ∧ _ ≤ unit (k*k*root/(base*base)) + _
      constructor <;> linarith only [h3,h4]

theorem mass_bounds (j : ℕ) (hj : j ≤ 12288) :
    unit (mass j) ≤ g (j*δ)*adjust (j*δ) ∧
       g (j*δ)*adjust (j*δ) ≤ unit (mass j) + 2/10^14 := by
  let d := 240000*step^4
  let w := d - 989*200*step^2 + 989^2*j*j
  have hw : adjust (j*δ) = (w:ℝ)/d := by
    unfold adjust δ h w d step
    rw [Nat.cast_add,Nat.cast_sub (by decide)]
    push_cast
    ring
  have hw0 : 0 ≤ adjust (j*δ) := by rw [hw]; exact div_nonneg (Nat.cast_nonneg w) (Nat.cast_nonneg d)
  have hw1 : adjust (j*δ) ≤ 2 := by
    have hu : (j:ℝ) ≤ 12288 := by exact_mod_cast hj
    unfold adjust δ h step
    norm_num
    nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg j) hu 2]
  have h0 := power_bounds 28 (j*j) (by nlinarith)
  have he : one^(j*j) = g (j*δ) := by
    rw [one,← Real.exp_nat_mul,g]
    congr 1
    push_cast
    ring
  rw [he] at h0
  have hf := floor_unit (powLow 28 (j*j)*w) (show 0<d by decide)
  have hd : unit (powLow 28 (j*j)*w)/d = unit (powLow 28 (j*j))*adjust (j*δ) := by
    rw [hw]
    unfold unit
    push_cast
    ring
  rw [hd] at hf
  change unit (powLow 28 (j*j)*w/d) ≤ _ ∧ _ ≤ unit (powLow 28 (j*j)*w/d) + _
  refine ⟨hf.1.trans (mul_le_mul_of_nonneg_right h0.1 hw0),?_⟩
  have hu : 0 ≤ unit 1 := by unfold unit; positivity
  have ha := mul_le_mul_of_nonneg_right h0.2 hw0
  have hb := mul_le_mul_of_nonneg_left hw1 hu
  have hc : unit 1 = 1/10^23 := by norm_num [unit,base]
  linarith only [hf.2,ha,hb,hc]

end Mediation.Ridge
