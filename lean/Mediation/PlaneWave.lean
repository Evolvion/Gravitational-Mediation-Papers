import Mediation.PlaneDensity

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Stationary momentum vectors, parametrized only by their common
phase frequency. This enlarges the physical test family. -/

variable {β : Type} [Fintype β]
open Mediation.Cell (density)

structure Orbit (β : Type) [Fintype β] where
  v : ℝ → β → ℂ
  ω : ℝ
  cont : ∀ i, Continuous fun t => v t i
  unit : ∀ t, ip (v t) (v t) = 1
  shift : ∀ t s d, ip (v (t+d)) (v (s+d)) = ip (v t) (v s)

def packet (K d : ℝ) (Y : β → ℝ) (y : β → ℂ) (t : ℝ) (i : β) :=
  y i * rot (K*t+d) (Y i)

theorem packet_phase (K d t s y : ℝ) :
    conj (rot (K*t+d) y) * rot (K*s+d) y = rot (K*(s-t)) y := by
  unfold rot
  rw [← Complex.exp_conj,← Complex.exp_add]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  congr 1
  ring

theorem packet_ip (K d : ℝ) (Y : β → ℝ) (y : β → ℂ) (t s : ℝ) :
    ip (packet K d Y y t) (packet K d Y y s) =
      ∑ i, conj (y i)*y i*rot (K*(s-t)) (Y i) := by
  simp only [ip,dotProduct,Pi.star_apply,Complex.star_def,packet,map_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← packet_phase K d]
  ring

def physical (K d : ℝ) (Y : β → ℝ) (y : β → ℂ) (hy : ip y y = 1) : Orbit β where
  v := packet K d Y y
  ω := K^2
  cont := by intro i; unfold packet rot; fun_prop
  unit := by
    intro t
    rw [packet_ip]
    simpa [ip,dotProduct,rot] using hy
  shift := by
    intro t s r
    rw [packet_ip,packet_ip,add_sub_add_right_eq_sub]

namespace Orbit
variable (o : Orbit β)

def phase (w : ℂ) (t : ℝ) := w * rot (-o.ω) t
def diagB (B : Sq β) (t : ℝ) := (form B (o.v t) (o.v t)).re
def edgeB (B : Sq β) (w : ℂ) (t : ℝ) :=
  (o.phase w t * form B (o.v (t+1)) (o.v t)).re

def integrand (B : Sq β) (x : Axis) (a b r t : ℝ) :=
  x.z * (a*o.diagB B t - b*o.diagB B (t+1)) + r*o.edgeB B x.w t

def corr (B : Sq β) (x : Axis) (h a b r : ℝ) :=
  ∫ t : ℝ, density h t * o.integrand B x a b r t

theorem phase_norm (w : ℂ) (t : ℝ) : ‖o.phase w t‖ = ‖w‖ := by
  rw [phase,norm_mul,rot_unit,mul_one]

theorem diag_cont (B : Sq β) : Continuous (o.diagB B) :=
  Complex.continuous_re.comp (form_cont (A:=fun _ => B) (fun _ _ => continuous_const) o.cont o.cont)

theorem edge_cont (B : Sq β) (w : ℂ) : Continuous (o.edgeB B w) := by
  have hc := form_cont (A:=fun _ => B) (x:=fun t => o.v (t+1)) (fun _ _ => continuous_const)
    (fun i => (o.cont i).comp (continuous_id'.add continuous_const)) o.cont
  exact Complex.continuous_re.comp ((show Continuous (o.phase w) by unfold phase rot; fun_prop).mul hc)

theorem diag_bound [DecidableEq β] {B : Sq β} (hb : Binary B) (t : ℝ) :
    |o.diagB B t| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (binary_bound hb (o.unit _) (o.unit _))

theorem edge_bound [DecidableEq β] {B : Sq β} (hb : Binary B) (w : ℂ) (t : ℝ) :
    |o.edgeB B w t| ≤ ‖w‖ := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,o.phase_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) (binary_bound hb (o.unit _) (o.unit _))

theorem diag_int [DecidableEq β] {h : ℝ} (hh : 0 < h) {B : Sq β} (hb : Binary B) (s : ℝ) :
    Integrable (fun t => density h t * o.diagB B (t+s)) volume :=
  f_times hh ((o.diag_cont B).comp (continuous_id'.add continuous_const))
    (fun t => o.diag_bound hb (t+s))

theorem edge_int [DecidableEq β] {h : ℝ} (hh : 0 < h) {B : Sq β} (hb : Binary B) (w : ℂ) :
    Integrable (fun t => density h t * o.edgeB B w t) volume :=
  f_times hh (o.edge_cont B w) (o.edge_bound hb w)

theorem corr_int [DecidableEq β] {h : ℝ} (hh : 0 < h) {B : Sq β} (hb : Binary B)
    (x : Axis) (a b r : ℝ) :
    Integrable (fun t => density h t * o.integrand B x a b r t) volume := by
  have h₀ := o.diag_int hh hb 0
  simp only [add_zero] at h₀
  convert (((h₀.const_mul a).sub ((o.diag_int hh hb 1).const_mul b)).const_mul x.z).add
    ((o.edge_int hh hb x.w).const_mul r) using 1
  ext t
  simp only [integrand,Pi.add_apply,Pi.sub_apply]
  ring

end Orbit

end Mediation.Planes
