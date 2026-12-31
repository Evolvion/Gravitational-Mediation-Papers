import Mediation.RidgeProjection

/-! Pointwise consistency of a finite clock. The readout may jump across
a bin boundary. Only continuity at the actual fractional momentum enters. -/

noncomputable section
namespace Mediation.Ridge
open scoped Matrix ComplexOrder ComplexConjugate Topology
open Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000

open Real Filter Set

theorem separation {x d : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hd : 0 < d) :
    ∃ a : ℝ, 0 < a ∧ ∀ y ∈ Icc (0:ℝ) 1, d ≤ dist y x → a ≤ ‖circle (x-y)-1‖ := by
  let S := Icc (0:ℝ) 1 ∩ {y : ℝ | d ≤ dist y x}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const
    (continuous_id'.dist continuous_const))
  by_cases hs : S.Nonempty
  · have hc : Continuous (fun y : ℝ => ‖circle (x-y)-1‖) := by unfold circle; fun_prop
    obtain ⟨z,hz,hm⟩ := hS.exists_isMinOn hs hc.continuousOn
    refine ⟨_,?_,fun y hy hy' => hm (show y ∈ S from ⟨hy,hy'⟩)⟩
    have hz' : d ≤ dist z x := hz.2
    have hne : x-z ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (hd.trans_le hz')).symm
    exact norm_pos_iff.mpr (sub_ne_zero.mpr
      (circle_ne (by linarith only [hx.1,hz.1.2]) (by linarith only [hx.2,hz.1.1]) hne))
  · exact ⟨1,zero_lt_one,fun y hy hy' => False.elim (hs ⟨y,hy,hy'⟩)⟩

def average (n : ℕ) (x : ℝ) (f : ℝ → ℝ) :=
  ∑ i : Fin n, prob i x * f (clock i)

theorem average_error {n : ℕ} (hn : 0<n) {x : ℝ} {a d ε : ℝ} (ha : 0<a) (hε : 0<ε)
    {f : ℝ → ℝ} (hb : ∀ y, |f y| ≤ 12)
    (hc : ∀ ⦃y : ℝ⦄, dist y x < d → dist (f y) (f x) < ε)
    (hs : ∀ y ∈ Icc (0:ℝ) 1, d ≤ dist y x → a ≤ ‖circle (x-y)-1‖) :
    |average n x f - f x| ≤ ε + 24*(2/a)^2/n := by
  have he : average n x f - f x = ∑ i : Fin n, prob i x * (f (clock i)-f x) := by
    simp only [average,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,prob_sum hn,one_mul]
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ i : Fin n, (prob i x * ε + (2/a)^2/(n:ℝ)^2*24))
  · apply Finset.sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (prob_nonneg _ _)]
    rcases lt_or_ge (dist (clock i) x) d with h|h
    · have h₁ := hc h
      rw [Real.dist_eq] at h₁
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h₁.le (prob_nonneg _ _))
        (by positivity)
    · have hi := clock_bounds i
      have h₁ : |f (clock i) - f x| ≤ 24 := by
        linarith only [abs_sub (f (clock i)) (f x),hb (clock i),hb x]
      exact le_add_of_nonneg_of_le (mul_nonneg (prob_nonneg _ _) hε.le)
        (mul_le_mul (prob_far i x ha (hs _ ⟨hi.1,hi.2.le⟩ h)) h₁ (abs_nonneg _) (by positivity))
  · rw [Finset.sum_add_distrib,← Finset.sum_mul,prob_sum hn,one_mul,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h₁ : (0:ℝ) < n := by exact_mod_cast hn
    apply le_of_eq
    field_simp

theorem concentration {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) {f : ℝ → ℝ}
    (hb : ∀ y, |f y| ≤ 12) (hc : ContinuousAt f x) :
    Tendsto (fun n : ℕ => average (n+1) x f) atTop (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd,hc'⟩ := Metric.continuousAt_iff.mp hc (ε/2) (by positivity)
  obtain ⟨a,ha,hs⟩ := separation hx hd
  have hl := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (24*(2/a)^2)
  rw [mul_zero] at hl
  filter_upwards [hl.eventually_lt_const (by positivity : 0<ε/2)] with n hn
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (average_error (Nat.succ_pos n) ha (by positivity : 0 < ε/2) hb hc' hs)
  rw [Nat.cast_succ]
  rw [← mul_div_assoc,mul_one] at hn
  linarith only [hn]

end Mediation.Ridge
