import Mediation.SqueezedScore
import Mediation.Choices

/-! A finite upper envelope before taking limits. The only local detector
inputs are vacuum and one- and two-photon response probabilities. -/

noncomputable section
namespace Mediation.Fock
open Mediation.Choices
set_option maxHeartbeats 2300000
variable {k : ℕ}

def inflation (u b : ℝ) := max 1 (u/b)

def envelope (k : ℕ) (u b : ℝ) :=
  b * (k+1:ℝ) * inflation u b ^ (k+2) / (k+2:ℝ)

theorem normalized_bound {t u b : ℝ} (ht : 0 ≤ t) (hb : 0 < b) (k : ℕ) :
    u*t - b*t^(k+2)/(k+2:ℝ) ≤ envelope k u b := by
  let z := inflation u b
  have hz : 1 ≤ z := le_max_left _ _
  have hn := zero_le_one.trans hz
  have hv : u ≤ z * b := (div_le_iff₀ hb).mp (le_max_right _ _)
  have he : u ≤ z^(k+1) * b := hv.trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hz (by omega)) hb.le)
  have hs := mul_le_mul_of_nonneg_right he ht
  have hp := mul_le_mul_of_nonneg_left (power_tangent ht hn (k+1)) hb.le
  rw [Nat.cast_succ] at hp
  unfold envelope
  change _ ≤ b * (k+1:ℝ) * z ^ (k+2) / (k+2:ℝ)
  field_simp
  linarith only [hp,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (k+2:ℝ))]

theorem local_bound {d x t q e c g : ℝ} (hd : 0 < d) (hx : 0 < x)
    (root : x^(k+1) = ((k+1).factorial:ℝ)*d)
    (ht : 0 ≤ t) (hc : 0 < c) (hg : 0 < g)
    (h : t^(k+2) ≤ c*((k+2).factorial:ℝ)*e) :
    q*t-g*e ≤ d*x * envelope k (q/d) (g/c) := by
  have h1 : g / c * t^(k+2) / ((k+2).factorial:ℝ) ≤ g*e := by
    field_simp
    exact h
  apply (sub_le_sub_left h1 (q*t)).trans
  have hh := normalized_bound (u:=q/d) (div_nonneg ht hx.le) (div_pos hg hc) k
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (mul_pos hd hx).le)
  rw [div_pow,pow_succ x (k+1),root,Nat.factorial_succ (k+1)]
  push_cast
  field_simp
  exact le_of_eq (by ring)

def charge (A B : Channel) (q : ℝ) := 1-q-vacuum A-vacuum B

def responseCost (k : ℕ) (A : Channel) (c : ℝ) : Prop :=
  response A 1 ^ (k+2) ≤ c*((k+2).factorial:ℝ)*vacuum A

theorem finite_envelope (A B : Channel) (ha : VacuumBasis A)
    {q d x c₁ c₂ : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1/4) (hd : 0 < d) (hx : 0 < x)
    (root : x^(k+1) = ((k+1).factorial:ℝ)*d)
    (h₁ : 0 < c₁) (h₂ : 0 < c₂) (hg : 0 < charge A B q)
    (ca : responseCost k A c₁) (cb : responseCost k B c₂) :
    score A B q ≤ (1-q^2) * (d*x *
      ((envelope k (q/d) (charge A B q/c₁) + envelope k (q/d) (charge A B q/c₂))/2) +
      q^2*(overlap A B 2+16*q)) := by
  apply (pure_bound A B ha hq hu).trans
  apply mul_le_mul_of_nonneg_left _ (by nlinarith : 0 ≤ 1-q^2)
  have hA := local_bound (q:=q) hd hx root (response_nonneg A 1) h₁ hg ca
  have hB := local_bound (q:=q) hd hx root (response_nonneg B 1) h₂ hg cb
  have ht := mul_le_mul_of_nonneg_left (overlap_mean A B 1) hq
  unfold charge at *
  linarith only [hA,hB,ht,sq_nonneg (vacuum A),sq_nonneg (vacuum B)]

end Mediation.Fock
