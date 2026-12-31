import Mediation.ScalarSum

/-! Taking the common-offset average. Compact support gives every
integrability fact, independently of orbit frequency and coefficients. -/

noncomputable section
namespace Mediation.Planes.ScalarTest
open scoped Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory Matrix Mediation.Field Mediation.Overlap
open Mediation.Twin Mediation.Ridge
open Mediation.Cell (site cubic indices pop splineError)
set_option maxHeartbeats 2400000

variable {ω h q v I : ℝ} {n m : ℤ} {F g : ℤ → ℝ}
variable {β : Type} [Fintype β]

def avg (f : ℝ → ℝ) := ∫ σ, cubic σ*f σ

theorem weighted_integrable {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun σ => cubic σ*f σ) :=
  (Cell.cubic_cont.mul hf).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a:=(-2:ℝ)) (b:=2)) (fun σ hs => by
      rw [Pi.mul_apply,Cell.cubic_support (x:=σ) (fun h => hs (Set.Ioc_subset_Icc_self h)),zero_mul]))

theorem avg_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun σ => f σ+g σ) = avg f + avg g := by
  simp only [avg,mul_add]
  exact integral_add (weighted_integrable hf) (weighted_integrable hg)

theorem avg_scale (r : ℝ) (f : ℝ → ℝ) : avg (fun σ => r*f σ) = r*avg f := by
  unfold avg
  simp_rw [mul_left_comm (cubic _) r]
  rw [integral_const_mul]

theorem avg_const (r : ℝ) : avg (fun _ => r) = r := by
  rw [avg,integral_mul_const,Cell.cubic_mass,one_mul]

theorem avg_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (e : ∀ σ, f σ ≤ g σ) :
    avg f ≤ avg g :=
  integral_mono (weighted_integrable hf) (weighted_integrable hg)
    (fun σ => mul_le_mul_of_nonneg_left (e σ) (Cell.cubic_nonneg _))

theorem wave_cont (n : ℤ) (s : Finset ℤ) (A : ℤ → ℝ) (ν : ℝ) (c : ℂ) :
    Continuous (wave n s A ν c) := by
  unfold wave site rot
  fun_prop

theorem avg_wave (n : ℤ) (s : Finset ℤ) (A : ℤ → ℝ) (ν : ℝ) (c : ℂ) :
    avg (wave n s A ν c) = (c*spectrum n s A ν).re := by
  let f (σ : ℝ) := c*((cubic σ:ℂ)*∑ j ∈ s, (A j:ℂ) * rot (-ν) (site n j σ))
  have cf : Continuous f := by
    have := Cell.cubic_cont
    unfold f rot site
    fun_prop
  have i : Integrable f := by
    apply cf.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_Icc (a:=(-2:ℝ)) (b:=2))
    intro σ hs
    simp [f,Cell.cubic_support (x:=σ) (fun h => hs (Set.Ioc_subset_Icc_self h))]
  have e (σ : ℝ) : cubic σ * wave n s A ν c σ = RCLike.re (f σ) := by
    change _ = (c*((cubic σ:ℂ)*∑ j ∈ s, (A j:ℂ) * rot (-ν) (site n j σ))).re
    rw [mul_left_comm c,Complex.re_ofReal_mul,Finset.mul_sum,Complex.re_sum,wave]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_left_comm c,Complex.re_ofReal_mul]
  unfold avg
  simp_rw [e]
  rw [integral_re i]
  unfold f spectrum
  rw [integral_const_mul]
  rfl

theorem observed_cont (o : Orbit β) (B : Sq β) (x : Axis)
    (n m : ℤ) (F : ℤ → ℝ) (q r : ℝ) : Continuous (observed o B x n m F q r) := by
  have a := o.diag_cont B
  have b := o.edge_cont B x.w
  unfold observed Orbit.integrand site
  fun_prop

theorem estimate_cont (o : Orbit β) (x : Axis)
    (n m : ℤ) (F g : ℤ → ℝ) (q r : ℝ) : Continuous (estimate o x n m F g q r) :=
  (continuous_const.add ((wave_cont _ _ _ _ _).const_mul _)).add
    ((wave_cont _ _ _ _ _).const_mul _)

def doubleCoef (o : Orbit β) (n m : ℤ) (F g : ℤ → ℝ) :=
  γ₂ o * spectrum n (middle n m) (O n F g) (2*o.ω)

def singleCoef (o : Orbit β) (n m : ℤ) (F g : ℤ → ℝ) (q : ℝ) :=
  o.γ * spectrum n (indices m) (D n F g q) o.ω

theorem estimate_avg (o : Orbit β) (x : Axis)
    (n m : ℤ) (F g : ℤ → ℝ) (q r : ℝ) :
    avg (estimate o x n m F g q r) =
      baseline n m F g q r x + r^2*(x.w^2*doubleCoef o n m F g).re +
      2*r*x.z*(x.w*singleCoef o n m F g q).re := by
  have left : Continuous (fun σ => baseline n m F g q r x +
      r^2 * wave n (middle n m) (O n F g) (2*o.ω) (x.w^2*γ₂ o) σ) :=
    continuous_const.add ((wave_cont _ _ _ _ _).const_mul _)
  unfold estimate
  rw [avg_add left
      ((wave_cont _ _ _ _ _).const_mul _),
    avg_add continuous_const ((wave_cont _ _ _ _ _).const_mul _),
    avg_const,avg_scale,avg_scale,avg_wave,avg_wave]
  simp only [doubleCoef,singleCoef,mul_assoc]

end Mediation.Planes.ScalarTest
