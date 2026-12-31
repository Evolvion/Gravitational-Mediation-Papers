import Mediation.HeraldBranch

/-! Running the successful filtered protocols on unnormalized native
operators. Success probabilities and discarded outcomes come from the
instrument traces. No pulse approximation is used. -/

noncomputable section
namespace Mediation.Herald
open Mediation.Spin Matrix
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

def emitted (p : Plane) := asMatrix (state p)

theorem emitted_trace (p : Plane) : (emitted p).trace = 1 := by
  rw [emitted,asMatrix,tensor_trace]
  simp [state,raw,frame]

theorem emitted_start : Produced (emitted (triplet 0)) 0 := by
  have e : emitted (triplet 0) = preparePair
      (fun i => (1/2:ℝ) • encode (pole i)) (fun i => (1/2:ℝ) • encode (pole i)) := by
    rw [emitted,asMatrix,parallel_start,map_smul,map_sum,preparePair]
    simp only [tensor_product,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,
      show (1/2:ℝ)*(1/2)=1/4 by norm_num]
  rw [e]
  exact Produced.start pole_state pole_state

theorem asMatrix_smul (t : ℝ) (Z : Grid) :
    asMatrix (t • Z) = t • asMatrix Z := map_smul tensorMap t (Matrix.of Z)

theorem asMatrix_pair (F : Local) (Z : Grid) :
    asMatrix (paired F Z) = localPair F F (asMatrix Z) := tensor_paired F Z

theorem asMatrix_bit (F : Local) (Z : Grid) :
    asMatrix (averageBit F Z) = toss F (asMatrix Z) := by
  rw [averageBit,asMatrix_smul,toss,← asMatrix_pair]
  exact congrArg (fun A : Native => (1/2:ℝ) • A)
    (map_add tensorMap (Matrix.of Z) (Matrix.of (paired F Z)))

theorem half_unitary : (quarter*quarter)ᴴ * (quarter*quarter) = 1 := by
  rw [Matrix.conjTranspose_mul,mul_assoc,← mul_assoc quarterᴴ quarter quarter,quarter_unitary,
    one_mul,quarter_unitary]

theorem pair_scale (F G : Local) (r : ℝ) (ρ : Native) :
    localPair F G (r • ρ) = r • localPair F G ρ := by
  rw [localPair,conjugate,Matrix.mul_smul,Matrix.smul_mul]
  rfl

theorem scale_toss (F : Local) (r : ℝ) (ρ : Native) :
    toss F (r • ρ) = r • toss F ρ := by
  rw [toss,toss,pair_scale,← smul_add,smul_comm]

theorem scale_evolve (d r : ℝ) (ρ : Native) :
    evolve d (r • ρ) = r • evolve d ρ := by
  ext i j
  simp only [evolve,Matrix.of_apply,Matrix.smul_apply,Complex.real_smul]
  ring

theorem Possible.average {P : ℝ} {Z : Grid} (h : Possible (P • asMatrix Z)) :
    Possible (P • asMatrix (Herald.average Z)) := by
  rw [Herald.average,asMatrix_bit,asMatrix_bit,asMatrix_bit,← scale_toss,← scale_toss,← scale_toss]
  exact ((h.toss half_unitary).toss quarter_unitary).toss exchange_unitary

theorem Possible.filtered {P d : ℝ} {Z : Grid} {F G : Local} (h : Possible (P • asMatrix Z))
    (hf : valid F) (hg : valid G) (hd : 0 < d) :
    Possible (P • asMatrix (filteredPulse F G Z d)) := by
  rw [filteredPulse,asMatrix_pair,evolve_eq,asMatrix_pair,← pair_scale,← scale_evolve,
    ← pair_scale]
  exact ((h.filter hg hg).evolve hd).filter hf hf

theorem Run.possible {p : Plane} {P : ℝ} (r : Run p P) : Possible (P • emitted p) := by
  induction r with
  | start => rw [one_smul]; exact ⟨_,emitted_start⟩
  | @phase p P v _ step ih =>
    have e : emitted v = localPair 1 (quarter*quarter) (emitted p) := by
      rw [emitted,emitted,asMatrix,asMatrix,← tensor_filter,transfer_one,one_mul,step]
    rw [e,← pair_scale]
    exact ih.filter (by simp [valid]) half_unitary.le
  | @filter p P v q d F G _ hf hg hd _ step ih =>
    have t := (Possible.filtered (Z := state p) ih hf hg hd).average
    rw [step,asMatrix_smul,smul_smul] at t
    exact t

theorem Run.produced {p : Plane} {P : ℝ} (r : Run p P) :
    Produced (P • emitted p) (1-P) := by
  obtain ⟨a,h⟩ := r.possible
  have t := h.balance.2.2
  rw [trace_smul,emitted_trace,Complex.real_smul,mul_one,Complex.ofReal_re] at t
  rwa [show 1-P = a by linarith only [t]]

theorem Run.positive {p : Plane} {P : ℝ} (r : Run p P) : (emitted p).PosSemidef := by
  have h := (run_probability r).1
  have e := r.produced.balance.1.smul (inv_nonneg.mpr h.le)
  rwa [inv_smul_smul₀ h.ne'] at e

end Mediation.Herald
