import Mediation.PolygonLimit

/-! Asymptotic signal of the full two-ring protocol. The small parameter
x is the squared displacement at Alice. A separate response amplitude at
Bob may be absorbed into the moments. B is his vacuum variance factor. -/

noncomputable section
namespace Mediation.RingProbe
open scoped Topology
open Filter Finset Mediation.Field
set_option maxHeartbeats 2300000
variable {k l : ℕ} {ι : Type*} {L : Filter ι} {B : ι → ℂ} {B₀ : ℂ}
  {x : ι → ℝ} {M : ι → Probe.Moments}

/-- Exactly the moment scale needed at order x^(k+2). -/
def Regular (k : ℕ) (L : Filter ι) (x : ι → ℝ) (M : ι → Probe.Moments) (B : ι → ℂ) : Prop :=
  ∀ a b, Tendsto (fun i => (M i a b - vacuum (B i) a b) / (x i : ℂ)^k) L (𝓝 0)

def exponentMap (k l : ℕ) : Probe.Moments →ₗ[ℂ] (Entry k l → ℂ) where
  toFun := exponent k l
  map_add' _ _ := by simp only [exponent,Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' _ _ := by simp only [exponent,Pi.smul_apply,smul_eq_mul,mul_smul,
    RingHom.id_apply,Finset.smul_sum]

theorem exponent_limit (h : Regular k L x M B) (e : Entry k l) :
    Tendsto (fun i => (exponent k l (M i) e - exponent k l (vacuum (B i)) e) /
      (x i : ℂ)^k) L (𝓝 0) := by
  have hh : Tendsto (fun i => ((x i : ℂ)^k)⁻¹ • (M i - vacuum (B i))) L (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro a
    apply tendsto_pi_nhds.mpr
    intro b
    simpa only [Pi.smul_apply,Pi.sub_apply,Pi.zero_apply,smul_eq_mul,← div_eq_inv_mul]
      using h a b
  have ht := ((exponentMap k l).continuous_of_finiteDimensional.tendsto 0).comp hh
  have he := tendsto_pi_nhds.mp ht e
  simp only [Function.comp_def,map_smul,map_sub,map_zero,Pi.zero_apply,Pi.smul_apply,
    Pi.sub_apply,smul_eq_mul,← div_eq_inv_mul] at he
  exact he

theorem perturbation (l : ℕ) (hx : Tendsto x L (𝓝 0)) (hn : ∀ i, x i ≠ 0)
    (hb : Tendsto B L (𝓝 B₀)) (hm : Regular k L x M B) :
    Tendsto (fun i => (test k l (kernel k l (M i) (x i)) -
      test k l (kernel k l (vacuum (B i)) (x i)) - ↑(x i) * drift (M i)) /
      (x i : ℂ)^(k+2)) L (𝓝 0) := by
  let f (i : ι) := kernel k l (M i) (x i) - kernel k l (vacuum (B i)) (x i) -
    (x i : ℂ) • (exponent k l (M i) - exponent k l (vacuum (B i)))
  have ht : Tendsto (fun i => (x i : ℂ)) L (𝓝 0) := by simpa using hx.ofReal
  have hf : Tendsto (fun i => test k l (f i) / (x i:ℂ)^(k+2)) L (𝓝 0) := by
    apply scored
    intro e
    have hu : Tendsto (fun i => exponent k l (vacuum (B i)) e) L
        (𝓝 (exponent k l (vacuum B₀) e)) := by
      simp only [vacuum_exponent,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
      exact (points_limit k l hb e).sub (tendsto_const_nhds.add hb)
    have hdiff := difference_limit ht (fun i => Complex.ofReal_ne_zero.mpr (hn i))
      hu (exponent_limit hm e)
    simpa only [f,kernel,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,add_sub_cancel] using hdiff
  have hz (v : ℂ) : drift (vacuum v) = 0 := by simp [drift,vacuum]
  simpa only [f,map_sub,map_smul,smul_eq_mul,test_exponent,hz,sub_zero] using hf

/-- The measured excess minus the exact linear response has a controlled
leading loss. Only the smaller ring contributes if the counts differ. -/
theorem signal (hkl : k ≤ l) (hx : Tendsto x L (𝓝 0)) (hn : ∀ i, x i ≠ 0)
    (hb : Tendsto B L (𝓝 B₀)) (hm : Regular k L x M B) :
    Tendsto (fun i => (excess (output k l (M i) (x i)) (-1) - x i*(drift (M i)).re) /
      x i^(k+2)) L (𝓝 ((penalty k l B₀).re / (k+2).factorial)) := by
  have he := (perturbation l hx hn hb hm).add (vacuum_score hkl hx hn hb)
  rw [zero_add] at he
  have hh : Tendsto (fun i => (test k l (kernel k l (M i) (x i)) -
      ↑(x i) * drift (M i)) / (x i:ℂ)^(k+2)) L
      (𝓝 (penalty k l B₀ / ((k+2).factorial:ℂ))) := by
    apply he.congr'
    filter_upwards with i
    ring
  have hr := (Complex.continuous_re.tendsto _).comp hh
  simpa only [Function.comp_def,excess_eq,← Complex.ofReal_pow,← Complex.ofReal_natCast,
    Complex.div_ofReal_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] using hr

end Mediation.RingProbe
