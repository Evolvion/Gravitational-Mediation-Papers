import Mediation.HeraldBell

/-! Appendix D, finite retries. A successful twirled state is stationary
under the equal-site bare generator. Resetting after failure gives an
explicit sequence of unconditional outputs with the same limiting scores. -/

noncomputable section
namespace Mediation.Herald
open Mediation.Spin Mediation.Limits Filter Set Topology NormedSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

def bare : Axis := ![0,0,1]

theorem stationary_rate (p : Plane) : operator bare 0 (state p) = 0 := by
  change applyRate bare 0 (state p) = 0
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [applyRate,bare,state,raw,frame,K,L,Fin.sum_univ_succ]

theorem stationary (p : Plane) (d : ℝ) : pulse bare 0 (state p) d = state p := by
  let f := pulse bare 0 (state p)
  have df (v) : HasDerivAt f 0 v := by
    have h := (hasDerivAt_exp_smul_const (operator bare 0) v).clm_apply
      (hasDerivAt_const v (state p))
    rw [mul_apply_eq_comp,stationary_rate,map_zero,zero_add] at h
    exact h
  have e := is_const_of_deriv_eq_zero (fun v => (df v).differentiableAt)
    (fun v => (df v).deriv) d 0
  simpa only [f,pulse_zero] using e

def slots (p : Plane) (P : ℝ) (n : ℕ) :=
  (1-(1-P)^n) • p + (1-P)^n • triplet 0

theorem no_slots (p : Plane) (P : ℝ) : slots p P 0 = triplet 0 := by simp [slots]

theorem next_slot (p : Plane) (P : ℝ) (n : ℕ) :
    slots p P (n+1) = P • p + (1-P) • slots p P n := by
  apply Prod.ext <;> simp [slots,pow_succ] <;> ring

theorem triplet_slots (s P : ℝ) (n : ℕ) :
    slots (triplet s) P n = triplet ((1-(1-P)^n)*s) := by
  apply Prod.ext <;> simp [slots,triplet]
  ring

theorem slots_state (p : Plane) (P : ℝ) (n : ℕ) :
    bell (slots p P n) = (1-(1-P)^n) • bell p + (1-P)^n • bell (triplet 0) := by
  rw [bell,bell,bell,← Matrix.diagonal_smul,← Matrix.diagonal_smul,Matrix.diagonal_add]
  congr 1
  funext i
  fin_cases i <;> simp [populations,slots,Complex.real_smul] <;> ring

theorem slots_limit (p : Plane) {P : ℝ} (h : P ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun n => read (slots p P n)) atTop (𝓝 (read p)) := by
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr h.2)
    (show 1-P < 1 by linarith only [h.1])
  have c : Continuous (fun t : ℝ => read ((1-t) • p + t • triplet 0)) :=
    read_cont.comp (by fun_prop)
  simpa only [Function.comp_def,sub_zero,one_smul,zero_smul,add_zero,slots] using
    (c.tendsto 0).comp lim

/-- Two operational alternatives. The finite pulses can be heralded
or repeated in slots with any fixed positive probability per attempt. -/
def Realizes (S : Set Output) (p : Plane) : Prop :=
  read p ∈ S ∨ ∃ P ∈ Ioc (0:ℝ) 1, ∀ n : ℕ, read (slots p P n) ∈ S

def singulars (S : Set Output) := {u ∈ S | u.1.det = 0}

theorem realization_limit {S : Set Output} {p : Plane} (h : Realizes S p) :
    read p ∈ closure S := by
  rcases h with hp|⟨P,hP,k⟩
  · exact subset_closure hp
  · exact mem_closure_of_tendsto (slots_limit p hP) (Eventually.of_forall k)

theorem realization_triplet {S : Set Output} {s : ℝ} (h : Realizes S (triplet s)) :
    read (triplet s) ∈ closure (singulars S) := by
  apply realization_limit
  rcases h with hp|⟨P,hP,k⟩
  · exact Or.inl ⟨hp,triplet_det s⟩
  · refine Or.inr ⟨P,hP,fun n => ⟨k n,?_⟩⟩
    rw [triplet_slots]
    exact triplet_det _

end Mediation.Herald
