import Mediation.ExponentialScale
import Mediation.PolygonVacuum

/-! Evaluation of the vacuum limit of the actual Fourier channel.
An arbitrary filter permits both continuous scales and sequences. -/

noncomputable section
namespace Mediation.RingProbe
open scoped Topology
open Filter Finset
set_option maxHeartbeats 2000000
variable {k l : ℕ} {ι : Type*} {L : Filter ι} {B : ι → ℂ} {B₀ : ℂ}

theorem scored {f : ι → Entry k l → ℂ} {g : ι → ℂ}
    (h : ∀ e, Tendsto (fun i => f i e / g i) L (𝓝 0)) :
    Tendsto (fun i => test k l (f i) / g i) L (𝓝 0) := by
  have hh : Tendsto (fun i => (g i)⁻¹ • f i) L (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro e
    simpa only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply,← div_eq_inv_mul] using h e
  have hc := (test k l).continuous_of_finiteDimensional.tendsto 0
  simpa only [Function.comp_def,map_smul,map_zero,smul_eq_mul,← div_eq_inv_mul] using hc.comp hh

def truncation (k l : ℕ) (B x : ℂ) : Entry k l → ℂ :=
  ∑ j ∈ range (k+2+1), (x^j / (j.factorial:ℂ)) • points k l B ^ j

theorem truncation_entry (B x : ℂ) (e : Entry k l) :
    truncation k l B x e = ∑ j ∈ range (k+2+1), (x * points k l B e)^j / (j.factorial:ℂ) := by
  simp only [truncation,Finset.sum_apply,Pi.smul_apply,Pi.pow_apply,smul_eq_mul,mul_pow,
    div_mul_eq_mul_div]

theorem test_truncation (hkl : k ≤ l) (B x : ℂ) :
    test k l (truncation k l B x) =
    (x^(k+2) / ((k+2).factorial:ℂ)) * penalty k l B := by
  rw [truncation,map_sum,sum_range_succ,map_smul,smul_eq_mul,vacuum_leading hkl]
  rw [add_eq_right]
  apply sum_eq_zero
  intro i hi
  rw [map_smul,vacuum_silent hkl B (mem_range.mp hi),smul_zero]

theorem points_limit (k l : ℕ) (hb : Tendsto B L (𝓝 B₀)) (e : Entry k l) :
    Tendsto (fun i => points k l (B i) e) L (𝓝 (points k l B₀ e)) := by
  simp only [points,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact tendsto_const_nhds.add (hb.mul_const _)

theorem penalty_limit (k l : ℕ) (hb : Tendsto B L (𝓝 B₀)) :
    Tendsto (fun i => penalty k l (B i)) L (𝓝 (penalty k l B₀)) := by
  unfold penalty
  by_cases h : k=l
  · simp only [ite_eq_left h]
    exact ((tendsto_const_nhds.add (hb.pow _)).neg).div_const _
  · simp only [ite_eq_right h]
    exact tendsto_const_nhds

theorem points_score {x : ι → ℂ} (hkl : k ≤ l) (hx : Tendsto x L (𝓝 0))
    (hn : ∀ i, x i ≠ 0) (hb : Tendsto B L (𝓝 B₀)) :
    Tendsto (fun i => test k l (fun e => Complex.exp (x i * points k l (B i) e)) /
      x i^(k+2)) L (𝓝 (penalty k l B₀ / ((k+2).factorial:ℂ))) := by
  let f (i : ι) := (fun e => Complex.exp (x i * points k l (B i) e)) -
    truncation k l (B i) (x i)
  have he : Tendsto (fun i => test k l (f i) / x i^(k+2)) L (𝓝 0) := by
    apply scored
    intro e
    simp only [f,Pi.sub_apply,truncation_entry]
    exact tail_limit _ hx hn (points_limit k l hb e)
  have ha := he.add ((penalty_limit k l hb).div_const ((k+2).factorial:ℂ))
  rw [zero_add] at ha
  apply ha.congr'
  filter_upwards with i
  rw [show test k l (f i) = _ from map_sub (test k l) _ _,test_truncation hkl]
  have h := hn i
  field_simp
  ring

theorem vacuum_score {x : ι → ℝ} (hkl : k ≤ l) (hx : Tendsto x L (𝓝 0))
    (hn : ∀ i, x i ≠ 0) (hb : Tendsto B L (𝓝 B₀)) :
    Tendsto (fun i => test k l (kernel k l (vacuum (B i)) (x i)) / (x i : ℂ)^(k+2)) L
      (𝓝 (penalty k l B₀ / ((k+2).factorial:ℂ))) := by
  have ht : Tendsto (fun i => (x i:ℂ)) L (𝓝 0) := by simpa using hx.ofReal
  have hh := points_score hkl ht (fun i => Complex.ofReal_ne_zero.mpr (hn i)) hb
  have he := ((ht.mul (tendsto_const_nhds (x:=(1:ℂ)) |>.add hb)).neg.cexp).mul hh
  rw [zero_mul,neg_zero,Complex.exp_zero,one_mul] at he
  apply he.congr'
  filter_upwards with i
  have eq : kernel k l (vacuum (B i)) (x i) =
      Complex.exp (-(↑(x i) * (1 + B i))) •
        (fun e => Complex.exp (↑(x i) * points k l (B i) e)) := by
    funext e
    simp only [kernel,vacuum_exponent,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,
      smul_eq_mul,mul_one,← Complex.exp_add]
    congr 1
    ring
  rw [eq,map_smul,smul_eq_mul,mul_div_assoc]

end Mediation.RingProbe
