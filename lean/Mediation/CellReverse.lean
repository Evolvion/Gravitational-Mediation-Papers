import Mediation.CellTile

/-! Population reflection. Replacing the orbit time by 1−t and
conjugating each transverse coordinate exchanges the two vertices.
The angular frequency and the two-axis condition are preserved. -/

noncomputable section
namespace Mediation.Cell
open scoped Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory Matrix Mediation.Field Mediation.Overlap
open Mediation.Twin Mediation.Ridge Mediation.Planes
set_option maxHeartbeats 2600000

variable {β : Type} [Fintype β] [DecidableEq β]

def reverseOrbit (o : Orbit β) : Orbit β where
  v t := o.v (1-t)
  ω := o.ω
  cont i := (o.cont i).comp (continuous_const.sub continuous_id)
  unit t := o.unit _
  shift t s d := by
    rw [show 1-(t+d)=1-t+(-d) by ring,show 1-(s+d)=1-s+(-d) by ring]
    exact o.shift _ _ _

def reverseAxis (x : Axis) : Axis :=
  ⟨-x.z,conj x.w,by rw [neg_sq,Complex.norm_conj,x.unit]⟩

theorem reverse_perp {x y : Axis} (ho : Perp x y) : Perp (reverseAxis x) (reverseAxis y) := by
  simp only [Perp,reverseAxis,Complex.conj_re,Complex.conj_im,neg_mul_neg]
  exact ho

omit [DecidableEq β] in
theorem reverse_phase (o : Orbit β) (w : ℂ) (t : ℝ) :
    (reverseOrbit o).phase (conj w) t = conj (o.phase w (-t)) := by
  have e : rot (-o.ω) t = rot o.ω (-t) := by
    unfold rot
    push_cast
    congr 1
    ring
  simp only [Orbit.phase,reverseOrbit,map_mul,Orbit.phase_star,e]

omit [DecidableEq β] in
theorem reverse_edge (o : Orbit β) {L : Sq β} (hl : L.IsHermitian) (w : ℂ) (t : ℝ) :
    (reverseOrbit o).edgeB L (conj w) t = o.edgeB L w (-t) := by
  rw [Orbit.edgeB,reverse_phase,Orbit.edgeB]
  simp only [reverseOrbit,show 1-(t+1) = -t by ring,show 1-t = -t+1 by ring]
  rw [form_swap hl (o.v (-t)),← map_mul,Complex.conj_re]

omit [DecidableEq β] in
theorem reverse_integrand (o : Orbit β) (x : Axis) {L : Sq β} (hl : L.IsHermitian)
    (a b k t : ℝ) :
    (reverseOrbit o).integrand L (reverseAxis x) b a k t = o.integrand L x a b k (-t) := by
  simp only [Orbit.integrand,reverseAxis,reverse_edge o hl]
  simp only [Orbit.diagB,reverseOrbit,show 1-(t+1) = -t by ring,
    show 1-t = -t+1 by ring]
  ring

omit [DecidableEq β] in
theorem reverse_corr (o : Orbit β) (x : Axis) {L : Sq β} (hl : L.IsHermitian) (h a b k : ℝ) :
    (reverseOrbit o).corr L (reverseAxis x) h b a k = o.corr L x h a b k := by
  unfold Orbit.corr
  rw [← integral_neg_eq_self (fun t => density h t * o.integrand L x a b k t)]
  simp only [reverse_integrand o x hl,density,neg_sq]

def PairTest.reverse (P : PairTest β) : PairTest β :=
  ⟨reverseOrbit P.o,P.L,P.R,P.hl,P.hr,reverseAxis P.x,reverseAxis P.y,reverse_perp P.orthogonal⟩

theorem ordered_population {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (unit : a+b=1)
    (order : b ≤ a) (mass : 0.04 < 4*a*b) :
    ∃ q : ℝ, 1 ≤ q ∧ q ≤ 10 ∧ pop q = a ∧ 1-pop q = b := by
  have pb : 0 < b := by
    by_contra! h
    have e := le_antisymm h hb
    rw [e] at mass
    norm_num at mass
  have one : a ≤ 1 := by linarith only [unit,hb]
  have low : 0.01 < b := by
    linarith only [mass,mul_le_mul_of_nonneg_right one hb]
  have e : pop (√(a/b)) = a := by
    rw [pop,Real.sq_sqrt (div_nonneg ha hb),div_eq_iff (by positivity)]
    field_simp
    linear_combination -a*unit
  exact ⟨√(a/b),Real.one_le_sqrt.mpr ((one_le_div pb).mpr order),
    Real.sqrt_le_iff.mpr ⟨by norm_num,(div_le_iff₀ pb).mpr (by linarith only [low,one])⟩,
    e,by linarith only [e,unit]⟩

end Mediation.Cell
