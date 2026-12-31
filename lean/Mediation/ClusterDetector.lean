import Mediation.ClusterSum

/-! A detector in displaced number coordinates. A change of origin is
allowed in every masked subexperiment and leaves its response unchanged.
No mask is applied operationally. Masking only decomposes the calculation. -/

noncomputable section
namespace Mediation.Krylov
open Finset Mediation.Fock
set_option maxHeartbeats 3200000

variable {n : ℕ} {a : Points n} {δ : ℝ} {A : Channel}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure Coordinates (A : Channel) (a : Points n) (v : ℂ → Register n)
    (D : Register n →ₗ[ℂ] E) : Prop where
  bounded : ∀ c, ‖v c‖ ≤ 1
  contraction : ∀ w, ‖D w‖ ≤ ‖w‖
  full : ∀ c, Hits A (sampled (shifted a c) (v c) D)
  partialSum : ∀ s k, ∃ t, ∀ c,
    HasSum (probTerm (sampled (shifted a c) (mask s (v c)) D) k) t

def Detector (n : ℕ) (A : Channel) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E)
    (a : Points n) (v : ℂ → Register n) (D : Register n →ₗ[ℂ] E), Coordinates A a v D

theorem cluster_sum_bound {a : Points (n+1)} {v : ℂ → Register (n+1)}
    {D : Register (n+1) →ₗ[ℂ] E} (H : Coordinates A a v D)
    {S : Idx (n+1) → Finset (Idx (n+1))} (hn : 0 < n) (hd : 0 < δ)
    (hδ : smallRadius n δ) (hs : Partition a δ S) (k : ℕ) :
    response A k ≤ (n+2:ℝ)^2 * total k * clusterNorm n δ (vacuum A)^2 := by
  choose t ht using fun i => H.partialSum (S i) k
  have hb (i : Idx (n+1)) : t i ≤ total k * clusterNorm n δ (vacuum A)^2 := by
    have hc := leading_nonneg n hd.le
    have he := scale_nonneg n (clusterCost n δ (vacuum A))
    have hg : 0 ≤ clusterNorm n δ (vacuum A) := by unfold clusterNorm; positivity
    rw [total,← tsum_mul_right]
    apply hasSum_le _ (ht i (a i)) ((majorant_summable k).mul_right _).hasSum
    intro l
    exact term_bound hg (amplitude_bound (cluster_words hn hd hδ hs i
      (H.bounded _) H.contraction (H.full _)) k l)
  have he := split_score hs _ _ _ (H.full 0) k t (fun i => ht i 0)
  apply he.trans
  apply (mul_le_mul_of_nonneg_left (sum_le_card_nsmul univ t _ (fun i _ => hb i))
    (by positivity : 0 ≤ ((n+1:ℕ):ℝ)+1)).trans_eq
  simp only [card_univ,Idx,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
  ring

def separate (n k : ℕ) (δ e : ℝ) :=
  ((n+2:ℝ)^2 * coarse n k δ (clusterCost n δ e))^(n+1) *
    scale n (clusterCost n δ e)^2 * price (n+1) δ ^ 2

def localFactor (n k : ℕ) (δ e : ℝ) :=
  if k = 1 then sharp n δ e else coarse n k δ e

def factor (n k : ℕ) (δ e : ℝ) :=
  max (localFactor (n+1) k δ e ^ (n+1)) (separate n k δ e)

theorem scale_power (hn : 0 < n) {e : ℝ} (he : 0 ≤ e) :
    (scale n e ^ 2) ^ n = e := by
  rw [← pow_mul,Nat.mul_comm,pow_mul,scale_pow hn,Real.sq_sqrt he]

theorem separated_power (hn : 0 < n) (k : ℕ)
    (hu : response A k ≤ (n+2:ℝ)^2 * total k * clusterNorm n δ (vacuum A)^2) :
    response A k ^ (n+1) ≤ separate n k δ (vacuum A) * vacuum A := by
  have he : 0 ≤ vacuum A := response_nonneg A 0
  have hc : 0 ≤ clusterCost n δ (vacuum A) := mul_nonneg (sq_nonneg _) he
  have hz : clusterNorm n δ (vacuum A) =
      (scale n (clusterCost n δ (vacuum A)) ^ (n-1) + leading n δ) *
        scale n (clusterCost n δ (vacuum A)) := by
    rw [add_mul,peel hn,clusterNorm]
  rw [hz,mul_pow,← mul_assoc, mul_assoc ((n+2:ℝ)^2) (total k)] at hu
  apply (pow_le_pow_left₀ (response_nonneg A k) hu (n+1)).trans_eq
  rw [mul_pow,pow_succ (scale n _ ^ 2),scale_power hn hc]
  unfold separate coarse clusterCost
  ring

theorem fixed_power (hn : 0 < n) (hd : 0 < δ) (hδ : smallRadius n δ)
    (hδ' : smallRadius (n+1) δ) (H : Detector (n+1) A) (k : ℕ) :
    response A k ^ (n+1) ≤ factor n k δ (vacuum A) * vacuum A := by
  obtain ⟨E,E₁,E₂,a,v,D,h⟩ := H
  have he : 0 ≤ vacuum A := response_nonneg A 0
  by_cases ha : ∀ i, ‖a i - a 0‖ ≤ δ
  · have hh : Realized (n+1) δ A := realize (a:=shifted a (a 0)) ha (h.bounded _)
      h.contraction (h.full _)
    obtain ⟨h₁,h₂⟩ := finite_local (by omega) hδ' hh
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
    unfold localFactor
    split
    next hk => subst k; exact h₁
    apply (pow_le_pow_left₀ (response_nonneg _ _) (h₂ k) (n+1)).trans_eq
    rw [mul_pow,scale_power (by omega) he]
  obtain ⟨S,hs⟩ := partition hd ha
  exact (separated_power hn k (cluster_sum_bound h hn hd hδ hs k)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) he)

end Mediation.Krylov
