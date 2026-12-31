import Mediation.TripleOperator

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! The weighted inner products recover the original two adjacent
edges exactly, including their separate local phases. -/

variable {β : Type} [Fintype β]
open Mediation.Cell (site cubic indices pop splineError PairTest)

namespace Triple

namespace Active
variable {b : Triple} {q : ℝ} (h : b.Active q)
include h

theorem diag_response (o : Orbit β) (t : ℝ) {w : ℂ} (hw : ‖w‖ = 1)
    {B : Sq β} (hb : B.IsHermitian) :
    b.metric q (b.Zcol q (o.sites w t)) ((o.sites w t).apply B) =
      b.s q * o.diagB B (t-1)+b.z q*o.diagB B t-b.t q * o.diagB B (t+1) := by
  rw [h.Z_bob _ hb]
  simp only [Orbit.sites,Orbit.backward,Orbit.forward]
  rw [Orbit.sites_diag (o.phase_norm w (t-1) |>.trans hw),Orbit.sites_diag
    ((Complex.norm_conj _).trans ((o.phase_norm _ _).trans hw))]
  rfl

theorem signal (o : Orbit β) (t k : ℝ) (M : Responses β)
    {x y : Axis} (f : Frame x y) :
    let W := o.sites f.w t
    b.metric q (b.Xcol q k W) (W.apply M.S) +
      b.metric q ((b.Zcol q W).lin (b.Ycol q k W) f.s f.c) (W.apply M.T) =
      b.x * f.reply o M (pop q) (1-pop q) k (t-1)+
      b.y * f.reply o M (pop q) (1-pop q) k t := by
  dsimp only
  rw [b.bilinear,h.X_bob _ _ M.hs,h.diag_response o t f.unit M.ht,h.Y_bob _ _ M.ht,
    o.sites_edge_l,o.sites_edge_r,o.sites_edge_l,o.sites_edge_r]
  simp only [Frame.reply,Orbit.edgeB,Orbit.phase,mul_assoc,sub_add_cancel,Triple.s,Triple.t,
    Triple.z]
  ring

end Active
end Triple

end Mediation.Planes
