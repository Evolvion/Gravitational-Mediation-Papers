import Mediation.AxialSlice

/-! A free partner can attenuate all transverse components by the
same factor. The resulting bound is uniform in the degree cutoff. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

def partner (X : Pattern) (c : ℝ) : Pattern := X - c • transverse X

theorem transverse_inner (X : Pattern) (i : ℕ) :
    ⟪X i, transverse X i⟫_ℝ = ‖transverse X i‖ ^ 2 := by
  rw [transverse_size]
  change ⟪X i,X i - X i 0 • e 0⟫_ℝ = _
  rw [inner_sub_right,real_inner_self_eq_norm_sq,real_inner_smul_right,
    real_inner_comm,coordinate,sq (X i 0)]

theorem partner_size (T : Finset ℕ) (X : Pattern) (c : ℝ) :
    amplitude T (partner X c) = amplitude T X - (2*c - c^2) * amplitude T (transverse X) := by
  rw [amplitude,amplitude,amplitude,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖X i - c • transverse X i‖ ^ 2 = _
  rw [norm_sub_sq_real,real_inner_smul_right,transverse_inner,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem partner_score (s : ℝ) (T : Finset ℕ) (X : Pattern) (c : ℝ) :
    interaction s T X (partner X c) = interaction s T X X -
      c * interaction s T (transverse X) (transverse X) := by
  have he : interaction s T X (transverse X) = interaction s T (transverse X) (transverse X) := by
    conv => lhs; arg 4; unfold transverse
    rw [interaction_sub,scalar_value,split_value s T X,add_sub_cancel_left]
  rw [← he]
  unfold partner
  rw [interaction_sub]
  congr 1
  unfold interaction
  simp only [Pi.smul_apply,map_smul,real_inner_smul_right,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem partner_eligible {A : Axes} {p : ℕ} {T : Finset ℕ} {X : Pattern}
    (hx : fits A p true T X) (c : ℝ) : eligible A p false T (partner X c) := by
  refine ⟨?_,?_,by simp [permitted]⟩
  · intro l hl hp
    simp [partner,transverse,longitudinal,hx.1.1 _ hl hp]
  · intro l hl n hn
    have hn0 : n ≠ 0 := by unfold order at hn; omega
    change (X l - c • (X l - X l 0 • e 0) : Modes) n = 0
    rw [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,lp.coeFn_sub,Pi.sub_apply,
      lp.coeFn_smul,Pi.smul_apply,hx.1.2.1 _ hl _ hn]
    simp [e,lp.single_apply,hn0]

theorem tradeoff {A : Axes} {p : ℕ} {T : Finset ℕ} {X : Pattern} {s : ℝ}
    (hs : 2 < s) (hx : fits A p true T X) {c : ℝ} (hc : 0 ≤ c) :
    interaction s T X X +
      (correlation A p true false s * (2*c-c^2)/2 - c * dipoleNorm p (radius hs)) *
        amplitude T (transverse X) ≤ correlation A p true false s := by
  have hb := (le_abs_self _).trans (homogeneous hs (fits_eligible hx) (partner_eligible hx c))
  have hi : Real.sqrt (amplitude T X) * Real.sqrt (amplitude T (partner X c)) ≤
      (amplitude T X + amplitude T (partner X c)) / 2 := by
    linarith only [sq_nonneg (Real.sqrt (amplitude T X) - Real.sqrt (amplitude T (partner X c))),
      Real.sq_sqrt (amp_nonneg T X), Real.sq_sqrt (amp_nonneg T (partner X c))]
  have hn := correlation_nonneg A p true false hs
  have ht := hb.trans (mul_le_mul_of_nonneg_left hi hn)
  rw [partner_score,partner_size] at ht
  linarith only [ht, mul_le_mul_of_nonneg_left (transverse_bound hs hx.1) hc,
    mul_le_of_le_one_right hn hx.1.2.2]

end Mediation.Harmonic
