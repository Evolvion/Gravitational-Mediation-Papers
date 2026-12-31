import Mediation.FourierProbe

/-! Exact squared norm and off-diagonal count of the pulled-back witness. -/

noncomputable section
namespace Mediation.Probe
open scoped ComplexConjugate
open Finset
set_option maxHeartbeats 3200000

theorem norm_identity {u : ℂ} (hu : ‖u‖ = 1) : u*conj u = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
  norm_num

theorem cast_sq (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z*conj z := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem total {u : ℂ} (hu : ‖u‖ = 1) : ∑ e, ‖weight u e‖^2 = 3/2 := by
  have hc (e : Entry) : conj (weight u e) =
      (conj u*atom d 0 e + u*atom 0 (-d) e - atom a (-a) e - atom b (-b) e
        - atom p (-p) e - atom q (-q) e)/18 := by simp [weight,map_ofNat]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [cast_sq,hc, mul_div_assoc',mul_sub,mul_add,
    mul_left_comm (weight u _) (conj u),mul_left_comm (weight u _) u,← sum_div,
    sum_sub_distrib,sum_add_distrib,← mul_sum,coefficient]
  simp (config := {decide := true}) [coeff,delta]
  linear_combination (1/2:ℂ) * (norm_identity hu)

theorem diagonal (u : ℂ) (s : Label) :
    weight u (s,s) = (u*wave (-d) s + conj u*wave d s - 4)/18 := by
  simp only [weight,atom,wave_zero,wave_mul,neg_add_cancel]
  ring

theorem diagonal_sum {u : ℂ} (hu : ‖u‖ = 1) : ∑ s, ‖weight u (s,s)‖^2 = 1/2 := by
  have h (s : Label) : weight u (s,s)*conj (weight u (s,s)) =
      (18 + u^2*wave (-d + -d) s + (conj u)^2*wave (d+d) s
          - 8*u*wave (-d) s - 8*conj u*wave d s)/324 := by
    have hc : wave (-d) s * wave d s = 1 := by rw [wave_mul, neg_add_cancel,wave_zero]
    rw [diagonal,← wave_mul,← wave_mul]
    simp only [map_div₀,map_sub,map_add,map_mul,wave_conj,neg_neg,starRingEnd_self_apply,
      map_ofNat]
    linear_combination (wave (-d) s*wave d s/162) * (norm_identity hu) + (1/162:ℂ) * hc
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [cast_sq,h,← sum_div,sum_sub_distrib,sum_add_distrib,← mul_sum,wave_sum]
  simp (config := {decide := true}) [Label,Site,ZMod.card]
  norm_num

def off : Finset Entry := univ.filter (fun e => e.1 ≠ e.2)

theorem decompose {M : Type*} [AddCommMonoid M] (f : Entry → M) :
    (∑ e ∈ off, f e) + (∑ s, f (s,s)) = ∑ e, f e := by
  have h := sum_filter_add_sum_filter_not univ (fun e : Entry => e.1 ≠ e.2) f
  simp only [ne_eq, not_not] at h
  rw [← h]
  congr 1

theorem count : off.card = 72 := by
  have h := decompose (fun _ => (1:ℕ))
  simp [Entry,Label,Site,ZMod.card] at h
  omega

theorem squared_cost {u : ℂ} (hu : ‖u‖ = 1) : ∑ e ∈ off, ‖weight u e‖^2 = 1 := by
  have h := decompose (fun e => ‖weight u e‖^2)
  rw [total hu,diagonal_sum hu] at h
  linarith

end Mediation.Probe
