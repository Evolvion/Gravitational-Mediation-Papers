import Mediation.HeraldPulse

/-! Continuity needed to approximate a pulse from a closure point by
genuine finite histories. Each pulse is fixed before varying its input. -/

noncomputable section
namespace Mediation.Herald
open Mediation.Spin NormedSpace Filter Set Topology
set_option maxHeartbeats 2600000

theorem advance_closure {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {T : Set Y} {x : X} {f : X → Y} (hx : x ∈ closure S)
    (hc : ContinuousAt f x) (h : ∀ᶠ z in 𝓝 x, z ∈ S → f z ∈ T) :
    f x ∈ closure T := by
  apply mem_closure_iff.mpr
  intro o ho hx'
  obtain ⟨z,hz,hz',hz''⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
    (h.and (show ∀ᶠ z in 𝓝 x, f z ∈ o from hc (ho.mem_nhds hx')))).exists
  exact ⟨f z,hz'',hz' hz⟩

theorem advance_pos {f : ℝ → ℝ} {D : ℝ} (hd : HasDerivAt f D 0) (hp : 0 < D) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), f 0 < f d := by
  have t := (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).mp
    hd.hasDerivWithinAt
  filter_upwards [t (Ioi_mem_nhds hp),self_mem_nhdsWithin] with d h h'
  change 0 < slope f 0 d at h
  rw [slope_def_field,sub_zero] at h
  change 0 < d at h'
  rw [lt_div_iff₀ h'] at h
  linarith only [h]

theorem advance_neg {f : ℝ → ℝ} {D : ℝ} (hd : HasDerivAt f D 0) (hp : D < 0) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), f d < f 0 := by
  simpa only [Pi.neg_apply,neg_lt_neg_iff] using advance_pos hd.neg (neg_pos.mpr hp)

theorem close_lt {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x : X} {b : ℝ}
    (hc : ContinuousAt f x) (h : f x < b) : ∀ᶠ z in 𝓝 x, f z < b :=
  hc (Iio_mem_nhds h)

theorem close_gt {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x : X} {b : ℝ}
    (hc : ContinuousAt f x) (h : b < f x) : ∀ᶠ z in 𝓝 x, b < f z :=
  hc (Ioi_mem_nhds h)

theorem state_cont : Continuous state := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases h : i=j
  · subst j
    fin_cases i <;> simp [state,raw,frame] <;> fun_prop
  · simp [state,raw,h]
    exact continuous_const

theorem output_cont (x u : Axis) (d : ℝ) (i j : Fin 4) :
    Continuous (fun p => out x u p d i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp
    ((exp (d • operator x u)).continuous.comp state_cont))

theorem trace_cont (x u : Axis) (d : ℝ) :
    Continuous (fun p => traceAt x u p d) := output_cont x u d 0 0

theorem trace_live (x u : Axis) (p : Plane) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < traceAt x u p d := by
  have c : ContinuousAt (traceAt x u p) 0 :=
    (pulse_deriv x u (state p) 0 0 0).continuousAt
  exact (close_gt c (by rw [(at_zero x u p).1]; norm_num)).filter_mono nhdsWithin_le_nhds

theorem turn_cont {x u : Axis} {p : Plane} {d : ℝ} (h : 0 < traceAt x u p d) :
    ContinuousAt (fun z => turn x u z d) p := by
  have hp : out x u p d 0 0 ≠ 0 := h.ne'
  have k (i) := (output_cont x u d i i).continuousAt (x:=p)
  exact (((k 1).add (k 2)).div ((k 0).const_mul 2) (mul_ne_zero (by norm_num) hp)).prodMk
    ((k 3).div (k 0) hp)

def X (r e : ℝ) : Axis := ![r,0,e⁻¹]
def U (r q e : ℝ) : Axis := ![q,0,-r*q*e]

/-- e=1/ℓ. Both constructions have |q|≤1. -/
theorem valid_vectors (r : ℝ) {q e : ℝ} (hq : q^2 ≤ 1) (he : e ∈ Ioo (0:ℝ) 1) :
    ortho (X r e) (U r q e) ∧ len (U r q e) < len (X r e) := by
  have p := he.1
  have h : 1 < e⁻¹ := one_lt_inv₀ p |>.mpr he.2
  constructor
  · simp [ortho,X,U,Fin.sum_univ_three]
    field_simp
    ring
  · simp [len,X,U,Fin.sum_univ_three,-inv_pow]
    have qe : q^2*e^2 ≤ 1 := by
      linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg e),
        show e^2 ≤ 1 by nlinarith only [p,he.2]]
    linarith only [hq,mul_le_mul_of_nonneg_left qe (sq_nonneg r),
      show 1 < (e⁻¹)^2 from one_lt_pow₀ h (by norm_num : (2:ℕ) ≠ 0)]

end Mediation.Herald
