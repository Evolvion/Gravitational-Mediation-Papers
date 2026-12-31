import Mediation.PhaseAverage
import Mediation.PartialTrace

/-! Raw Bell experiments in rescaled coordinates X = kx, Y = y.
The two noise coordinates are C and D = u/C. Arbitrary finite spectator
labels are allowed. A shared phase changes only the separable input. -/

noncomputable section
namespace Mediation.Overlap
open scoped Matrix ComplexOrder ComplexConjugate
open Matrix Mediation.Field
set_option maxHeartbeats 4400000

def Binary {ι : Type} [DecidableEq ι] (A : Sq ι) :=
  (1 + A).PosSemidef ∧ (1 - A).PosSemidef

/-- Alice has two coordinate values. Local spectral projectors can have
arbitrary multiplicities. Bob's real coordinate list may also repeat. -/
structure Run where
  m : ℕ
  n : ℕ
  branch : Fin m → Bool
  loc : Bool → ℝ
  Y : Fin n → ℝ
  input : Pair (Fin m) (Fin n)
  sep : Separable input
  norm : input.trace = 1
  A : Bool → Sq (Fin m)
  B : Bool → Sq (Fin n)
  ha : ∀ i, Binary (A i)
  hb : ∀ i, Binary (B i)

abbrev Label (r : Run) := Fin r.m × Fin r.n
abbrev Entry (r : Run) := Label r × Label r

def X (r : Run) (i : Fin r.m) := r.loc (r.branch i)
def dx (r : Run) (e : Entry r) := X r e.1.1 - X r e.2.1
def dy (r : Run) (e : Entry r) := r.Y e.1.2 - r.Y e.2.2
def action (r : Run) (e : Entry r) := X r e.1.1 * r.Y e.1.2 - X r e.2.1 * r.Y e.2.2

def witness (r : Run) (e : Entry r) :=
  r.A false e.2.1 e.1.1 * (r.B false e.2.2 e.1.2 + r.B true e.2.2 e.1.2) +
  r.A true e.2.1 e.1.1 * (r.B false e.2.2 e.1.2 - r.B true e.2.2 e.1.2)

def term (r : Run) (C D : ℝ) (e : Entry r) :=
  r.input e.1 e.2 * (damping C (dx r e + dy r e) * damping D (dx r e) *
    rot 1 (action r e)) * witness r e

def score (r : Run) (C D : ℝ) := (∑ e, term r C D e).re

theorem raw_score (r : Run) (C k : ℝ) (hk : k ≠ 0) :
    score r C (C*(1/k^2-1)) =
      (∑ e : Entry r, r.input e.1 e.2 * Bell.factor C k (X r e.1.1/k)
        (r.Y e.1.2) (X r e.2.1/k) (r.Y e.2.2) * witness r e).re := by
  simp only [score,term,dx,dy,action,rescale C k _ _ _ _ hk,mul_div_cancel₀ _ hk]

theorem continuous_score (r : Run) (C : ℝ) : Continuous (fun D => score r C D) := by
  unfold score term damping
  fun_prop

theorem rot_unit (s x : ℝ) : ‖rot s x‖ = 1 := by
  rw [rot,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]

def shift {α β : Type} (ρ : Pair α β) (f : α → ℂ) (g : β → ℂ) : Pair α β :=
  Matrix.of fun s t => ρ s t * (f s.1*conj (f t.1)) * (g s.2*conj (g t.2))

theorem shift_sep {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {ρ : Pair α β} (hs : Separable ρ) (f : α → ℂ) (g : β → ℂ) :
    Separable (shift ρ f g) := by
  obtain ⟨n,U,V,hu,hv,he⟩ := hs
  refine ⟨n, fun i => shifted (U i) (fun a => conj (f a)),
    fun i => shifted (V i) (fun b => conj (g b)),fun i => shifted_positive (hu i) _,
    fun i => shifted_positive (hv i) _,?_⟩
  intro i j k l
  simp only [shift,of_apply,he,Finset.sum_mul,shifted_entry,starRingEnd_self_apply]
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem shift_trace {α β : Type} [Fintype α] [Fintype β] (ρ : Pair α β)
    {f : α → ℂ} {g : β → ℂ} (hf : ∀ a, ‖f a‖ = 1) (hg : ∀ b, ‖g b‖ = 1) :
    (shift ρ f g).trace = ρ.trace := by
  simp [trace,shift,Complex.mul_conj,Complex.normSq_eq_norm_sq,hf,hg]

def phase (r : Run) (z w : ℝ) : Run :=
  let f := fun i => rot (X r i) z
  let g := fun j => rot (r.Y j) w
  { r with
    input := shift r.input f g
    sep := shift_sep r.sep f g
    norm := (shift_trace r.input (f:=f) (g:=g) (fun _ => rot_unit _ _)
      (fun _ => rot_unit _ _)).trans r.norm }

theorem rot_pair (s t x : ℝ) : rot s x * conj (rot t x) = rot (s-t) x := by
  unfold rot
  rw [← Complex.exp_conj,← Complex.exp_add]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_sub]
  congr 1
  ring

theorem local_phases (r : Run) (C D z w : ℝ) :
    score (phase r z w) C D =
      (∑ e, term r C D e * rot (dx r e) z * rot (dy r e) w).re := by
  apply congrArg Complex.re
  apply Finset.sum_congr rfl
  intro e _
  simp only [term,phase,shift,of_apply,action,witness,dx,dy,X,rot_pair]
  ring

end Mediation.Overlap
