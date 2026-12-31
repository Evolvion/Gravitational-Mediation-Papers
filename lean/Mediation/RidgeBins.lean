import Mediation.RidgeMass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A direct midpoint estimate with a quadratic correction. Pairing
opposite offsets removes both odd orders before integration. -/

noncomputable section
namespace Mediation.Ridge
open Real intervalIntegral
set_option maxHeartbeats 3200000

theorem g_cont : Continuous g := by unfold g; fun_prop
theorem g_pos (x : ℝ) : 0 < g x := exp_pos _
theorem g_unit (x : ℝ) : g x ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num [h]) (sq_nonneg _))
theorem g_even (x : ℝ) : g (-x) = g x := by rw [g,neg_sq,g]
theorem delta_pos : 0 < δ := by norm_num [δ,step]

private theorem cubic {x : ℝ} (hx : |x| ≤ 38/10^4) :
    |exp x - (1+x+x^2/2+x^3/6)| ≤ 11/10^12 := by
  have H := exp_bound (x:=x) (by linarith) (n:=4) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at H
  linarith only [H,pow_le_pow_left₀ (abs_nonneg _) hx 4]

private theorem even_cubic {a b : ℝ} (ha : |a| ≤ 37/10^4) (hb : |b| ≤ 15/10^8) :
    |exp (b+a)+exp (b-a)-2*(1+b+a^2/2)| ≤ 30/10^12 := by
  have h₁ := abs_le.mp (cubic (x:=b+a) (by linarith only [abs_add_le b a,hb,ha]))
  have h₂ := abs_le.mp (cubic (x:=b-a) (by rw [sub_eq_add_neg]; linarith only [abs_add_le b (-a),abs_neg a,hb,ha]))
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at h₃
  have h₄ := abs_le.mp (show |b^3| ≤ (15/10^8)^3 by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hb _)
  have h₅ := abs_le.mp (show |b*a^2| ≤ (15/10^8)*(37/10^4)^2 by
    rw [abs_mul,abs_pow]
    exact mul_le_mul hb (pow_le_pow_left₀ (abs_nonneg _) ha _) (by positivity) (by norm_num))
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,sq_nonneg b]

theorem paired {m e : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 3/2) (he : 0 ≤ e) (he' : e ≤ δ) :
    |g (m+e)+g (m-e)-2*g m*(1+((2*h*m^2-1)*h)*e^2)| ≤ 30/10^12 := by
  let a := -2*h*m*e
  let b := -h*e^2
  have ha : |a| ≤ 37/10^4 := by
    have hh := mul_le_mul hm' he' he (by norm_num)
    norm_num [δ,step] at hh
    unfold a h
    exact abs_le.mpr ⟨by linarith only [hh],by linarith only [mul_nonneg hm he]⟩
  have hb : |b| ≤ 15/10^8 := by
    have hh := pow_le_pow_left₀ he he' 2
    norm_num [δ,step] at hh
    unfold b h
    exact abs_le.mpr ⟨by linarith only [hh],by linarith only [sq_nonneg e]⟩
  have h₁ : g (m+e) = g m * exp (b+a) := by
    rw [g,g,← exp_add]; unfold a b; congr 1; ring
  have h₂ : g (m-e) = g m * exp (b-a) := by
    rw [g,g,← exp_add]; unfold a b; congr 1; ring
  rw [h₁,h₂,show g m * exp (b+a)+g m * exp (b-a)-2*g m*(1+((2*h*m^2-1)*h)*e^2)
      = g m * (exp (b+a)+exp (b-a)-2*(1+b+a^2/2)) by unfold a b; ring,
    abs_mul,abs_of_pos (g_pos m)]
  exact (mul_le_mul (g_unit m) (even_cubic ha hb) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

def bin (j : ℕ) := ∫ t in (j:ℝ)*δ-δ..(j:ℝ)*δ+δ, g t

theorem bin_bounds {j : ℕ} (hj : j ≤ 12288) :
    |bin j - 2*δ*unit (mass j)| ≤ 2*δ*(2/10^11) := by
  let m := (j:ℝ)*δ
  let b := (2*h*m^2-1)*h
  have hm : 0 ≤ m := mul_nonneg (Nat.cast_nonneg _) delta_pos.le
  have hm' : m ≤ 3/2 := by
    have hh : (j:ℝ) ≤ 12288 := by exact_mod_cast hj
    unfold m δ step
    linarith
  have hf : Continuous (fun t => g (m+t)) := g_cont.comp (continuous_const.add continuous_id')
  have hf' : Continuous (fun t => g (m-t)) := g_cont.comp (continuous_const.sub continuous_id')
  have H : ‖∫ e in (0:ℝ)..δ, (g (m+e)+g (m-e)-2*g m*(1+b*e^2))‖ ≤
      (30/10^12)*|δ-0| := by
    apply norm_integral_le_of_norm_le_const
    intro e he
    rw [Set.uIoc_of_le delta_pos.le] at he
    rw [Real.norm_eq_abs]
    exact paired hm hm' he.1.le he.2
  have hdist : ∫ t in (0:ℝ)..δ, (g (m+t)+g (m-t)) = bin j := by
    rw [integral_add (hf.intervalIntegrable _ _) (hf'.intervalIntegrable _ _),
      integral_comp_add_left g,integral_comp_sub_left g,add_zero,sub_zero,add_comm]
    exact integral_add_adjacent_intervals (g_cont.intervalIntegrable _ _) (g_cont.intervalIntegrable _ _)
  have hpoly : ∫ e in (0:ℝ)..δ, 2*g m*(1+b*e^2) = 2*δ*(g m*adjust m) := by
    rw [integral_const_mul,integral_add (by exact continuous_const.intervalIntegrable _ _)
      (by exact (show Continuous (fun e : ℝ => b*e^2) by fun_prop).intervalIntegrable _ _),
      integral_const,integral_const_mul,integral_pow,smul_eq_mul]
    unfold b adjust δ step
    norm_num
    ring
  rw [Real.norm_eq_abs,sub_zero,abs_of_pos delta_pos,
    integral_sub ((show Continuous (fun t => g (m+t)+g (m-t)) from hf.add hf').intervalIntegrable _ _)
      ((show Continuous (fun e : ℝ => 2*g m*(1+b*e^2)) by fun_prop).intervalIntegrable _ _),
    hdist,hpoly] at H
  have hm0 : unit (mass j) ≤ g m*adjust m ∧
      g m*adjust m ≤ unit (mass j)+2/10^14 := mass_bounds j hj
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp H,delta_pos,
    mul_le_mul_of_nonneg_left hm0.1 delta_pos.le,mul_le_mul_of_nonneg_left hm0.2 delta_pos.le]

end Mediation.Ridge
