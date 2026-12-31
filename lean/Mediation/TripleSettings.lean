import Mediation.TripleFrame

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Rotate the two Bob settings with the same real orthogonal
matrix used for the spin frame. They retain a joint contraction
bound on every column. -/

variable {β : Type} [Fintype β]
open Mediation.Cell (site cubic indices pop splineError PairTest)

structure Responses (β : Type) [Fintype β] where
  S : Sq β
  T : Sq β
  hs : S.IsHermitian
  ht : T.IsHermitian
  bound : ∀ z, cost (S *ᵥ z) + cost (T *ᵥ z) ≤ cost z

def mix (L R : Sq β) (a b : ℝ) := a • L + b • R

omit [Fintype β] in
theorem mix_hermitian {L R : Sq β} (hl : L.IsHermitian) (hr : R.IsHermitian)
    (a b : ℝ) : (mix L R a b).IsHermitian := by
  rw [mix,IsHermitian,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,
    star_trivial,star_trivial,hl.eq,hr.eq]

theorem mix_apply (L R : Sq β) (a b : ℝ) (z : β → ℂ) :
    mix L R a b *ᵥ z = a • (L *ᵥ z) + b • (R *ᵥ z) := by
  rw [mix,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec]

theorem cost_mix (L R : Sq β) (a b : ℝ) (z : β → ℂ) :
    cost (mix L R a b *ᵥ z) =
    a^2*cost (L *ᵥ z) + b^2*cost (R *ᵥ z) + 2*a*b*dp (L *ᵥ z) (R *ᵥ z) := by
  rw [mix_apply,cost_add,cost_scale,cost_scale,dp_scale,dp_symm _ (L *ᵥ z),dp_scale,
    dp_symm (L *ᵥ z) (R *ᵥ z)]
  ring

theorem mix_bound_pair [DecidableEq β] {L R : Sq β} (hl : Binary L) (hr : Binary R)
    {r t u v : ℝ} (h : r^2+t^2=1) (k : u^2+v^2=1) (z : β → ℂ) :
    cost (mix L R (r*u) (t*v) *ᵥ z) + cost (mix L R (-r*v) (t*u) *ᵥ z) ≤ cost z := by
  rw [cost_mix,cost_mix]
  linear_combination (r^2*cost (L *ᵥ z)+t^2*cost (R *ᵥ z))*k +
    cost z*h + r^2*contract hl z + t^2*contract hr z

theorem form_mix (L R : Sq β) (a b : ℝ) (x y : β → ℂ) :
    form (mix L R a b) x y = a*form L x y + b*form R x y := by
  unfold form ip
  rw [mix_apply,dotProduct_add,dotProduct_smul,dotProduct_smul,
    Complex.real_smul,Complex.real_smul]

theorem diag_mix (o : Orbit β) (L R : Sq β) (a b t : ℝ) :
    o.diagB (mix L R a b) t = a*o.diagB L t + b*o.diagB R t := by
  rw [Orbit.diagB,form_mix,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  rfl

theorem edge_mix (o : Orbit β) (L R : Sq β) (a b : ℝ) (w : ℂ) (t : ℝ) :
    o.edgeB (mix L R a b) w t = a*o.edgeB L w t + b*o.edgeB R w t := by
  unfold Orbit.edgeB
  rw [form_mix,mul_add,mul_left_comm _ (a:ℂ),mul_left_comm _ (b:ℂ),Complex.add_re,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]

theorem edge_linear (o : Orbit β) (B : Sq β) (a b : ℝ) (w w' : ℂ) (t : ℝ) :
    o.edgeB B (a*w+b*w') t = a*o.edgeB B w t + b*o.edgeB B w' t := by
  simp only [Orbit.edgeB,Orbit.phase,add_mul,mul_assoc,Complex.add_re,Complex.re_ofReal_mul]

namespace Frame
variable {x y : Axis} (f : Frame x y)

def responses [DecidableEq β] {L R : Sq β} (hl : Binary L) (hr : Binary R)
    {r t : ℝ} (h : r^2+t^2=1) : Responses β where
  S := mix L R (r*f.u) (t*f.v)
  T := mix L R (-r*f.v) (t*f.u)
  hs := mix_hermitian (hermitian hl) (hermitian hr) _ _
  ht := mix_hermitian (hermitian hl) (hermitian hr) _ _
  bound := mix_bound_pair hl hr h f.rotate

def reply (o : Orbit β) (M : Responses β) (a b ρ t : ℝ) :=
  f.s * (a*o.diagB M.T t-b*o.diagB M.T (t+1)) +
  ρ*(o.edgeB M.S f.w t + f.c*o.edgeB M.T (Complex.I*f.w) t)

theorem reply_eq [DecidableEq β] (o : Orbit β) {L R : Sq β} (hl : Binary L) (hr : Binary R)
    {r t : ℝ} (h : r^2+t^2=1) (a b ρ z : ℝ) :
    f.reply o (f.responses hl hr h) a b ρ z =
      r*o.integrand L x a b ρ z+t*o.integrand R y a b ρ z := by
  have hx : x.w = f.u*f.w + ((-f.v*f.c:ℝ):ℂ)*(Complex.I*f.w) := by
    rw [f.firstW]
    push_cast
    ring
  have hy : y.w = f.v*f.w + ((f.u*f.c:ℝ):ℂ)*(Complex.I*f.w) := by
    rw [f.secondW]
    push_cast
    ring
  simp only [reply,responses,diag_mix,edge_mix,Orbit.integrand,f.first,f.second,hx,hy,edge_linear]
  ring

end Frame

end Mediation.Planes
