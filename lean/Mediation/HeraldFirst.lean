import Mediation.HeraldContinuous
import Mediation.HeraldStrip

/-! Appendix D, first stage. Exact triplet preservation, the finite-ℓ
speed and the sharp threshold at which its limiting value vanishes. -/

noncomputable section
namespace Mediation.Herald
open Mediation.Spin Mediation.Limits Filter Set Topology
set_option maxHeartbeats 3200000

def triplet (s : ℝ) : Plane := ((1+s)/2,-s)
def select (s : ℝ) := 3*(1-s^2)/(4*((1+s)/2+s))
def speedOne (s e : ℝ) := 9*(1-s^2)^2/(16*((1+s)/2+s)) -
  s*(1+(1+s)/2) - (1-s^2)*(select s)^2*e^2
def nextOne (x u : Axis) (s d : ℝ) := -(turn x u (triplet s) d).2

theorem triplet_preserved {x u : Axis} {s d : ℝ} (ho : ortho x u)
    (hl : 0 < traceAt x u (triplet s) d) :
    turn x u (triplet s) d = triplet (nextOne x u s d) := by
  let Z := out x u (triplet s) d
  have p : 0 < Z 0 0 := hl
  have h : antisym Z = 0 := by
    refine (conserved ho (state (triplet s)) d).trans ?_
    simp [antisym,state,raw,frame,triplet]
    ring
  change twirl Z = ((1 + -(twirl Z).2)/2, - -(twirl Z).2)
  apply Prod.ext
  · simp only [twirl]
    field_simp
    unfold antisym at h
    linarith only [h]
  · simp

theorem triplet_derivative {s e : ℝ} (hs : 0 ≤ s) (he : 0 < e) :
    HasDerivAt (nextOne (X (select s) e) (U (select s) 1 e) s) (speedOne s e) 0 := by
  have h (r : ℝ) :
      -instantaneous (X r e) (U r 1 e) (triplet s) 3 =
      -(1-s^2)*r^2*e^2-((1+s)/2+s)*r^2-s*(1+(1+s)/2)+3/2*(1-s^2)*r := by
    simp [instantaneous,X,U,triplet,rate,frame,K,L,Fin.sum_univ_succ]
    field_simp
    ring
  have der := (turn_deriv (X (select s) e) (U (select s) 1 e) (triplet s)).2.neg
  rw [h] at der
  convert der using 1
  · rfl
  · have a : 0 < (1+s)/2+s := by linarith
    unfold speedOne select
    field_simp
    ring

def threshold (s : ℝ) := 9*(1-s^2)^2-4*s*(3+s)*(1+3*s)

theorem threshold_root : threshold s3 = 0 := by
  have p : 0 < lambda3+1 := by linarith only [lambda_interval]
  unfold threshold s3
  field_simp
  linear_combination -16*lambda_root

theorem threshold_pos {s : ℝ} (hs : 0 ≤ s) (hu : s < s3) : 0 < threshold s := by
  have e := pow_le_pow_left₀ hs hu.le 2
  have q : 0 ≤ 1-s3^2 := by nlinarith only [rank_three]
  have v := pow_le_pow_left₀ q (sub_le_sub_left e 1) 2
  have p : s*(3+s) < s3*(3+s3) := by linarith only [hu,e]
  have g : s*(3+s)*(1+3*s) < s3*(3+s3)*(1+3*s3) :=
    mul_lt_mul_of_pos_of_nonneg' p (by linarith only [hu]) (by positivity)
      (by have a := hs.trans hu.le; positivity)
  have k := threshold_root
  unfold threshold at k ⊢
  linarith only [v,k,g]

theorem finite_choice {s : ℝ} (hs : 0 ≤ s) (hu : s < s3) :
    ∃ e ∈ Ioo (0:ℝ) 1, 0 < speedOne s e := by
  have e := threshold_pos hs hu
  have p : 0 < speedOne s 0 := by
    have a : 0 < (1+s)/2+s := by linarith
    unfold speedOne
    field_simp
    unfold threshold at e
    linarith only [e]
  have c : ContinuousAt (speedOne s) 0 := by unfold speedOne; fun_prop
  have h : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioo (0:ℝ) 1 ∧ 0 < speedOne s e :=
    (show ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhdsGT zero_lt_one).and
      ((close_gt c p).filter_mono nhdsWithin_le_nhds)
  exact h.exists

end Mediation.Herald
