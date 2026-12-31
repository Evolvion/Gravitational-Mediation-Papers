import Mediation.RidgeEdges

/-! Two four-mode bases, selected on opposite half-cells. Reversing
the chain swaps the Bob settings and reverses the outcomes. This
retains the same gain on the reflected momentum edges. -/

noncomputable section
namespace Mediation.Ridge
open scoped Matrix ComplexOrder ComplexConjugate Topology
open Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000


def slot (r : Bool) (x : ℝ) (j : Four) :=
  if r then -1-x+((j.rev:ℕ):ℝ) else x-1+((j:ℕ):ℝ)
def frame (r : Bool) (x : ℝ) : Sq Four :=
  Matrix.of fun i j => chip (slot r x j) i
def choose (r : Bool) (A : Bool → Sq Four) (b : Bool) :=
  if r then -A (!b) else A b
def block (r : Bool) (ω x p q : ℝ) (b : Bool) :=
  frame r x * choose r (core ω x p q) b * (frame r x)ᴴ

theorem slot_pos (x : ℝ) :
    slot false x 0 = x-1 ∧ slot false x 1 = x ∧
    slot false x 2 = x+1 ∧ slot false x 3 = x+1+1 := by
  simp [slot]
  constructor <;> ring

theorem slot_neg (x : ℝ) :
    slot true x 0 = -(x-1)+1 ∧ slot true x 1 = -(x-1) ∧
    slot true x 2 = -x ∧ slot true x 3 = -(x+1) := by
  norm_num [slot,Fin.rev]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem frame_orth (r : Bool) (x : ℝ) : (frame r x)ᴴ * frame r x = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  change ip (chip (slot r x i)) (chip (slot r x j)) = _
  cases r
  · simpa only [slot,chip,Bool.false_eq_true,ite_false,Nat.cast_ofNat] using
      shifted_tag (n:=4) (by decide) (x-1) i j
  · simpa only [slot,chip,ite_true,Nat.cast_ofNat,Fin.rev_inj] using
      shifted_tag (n:=4) (by decide) (-1-x) i.rev j.rev

theorem block_sharp (r : Bool) (ω x p q : ℝ) (b : Bool) : Sharp (block r ω x p q b) := by
  apply sharp_rotate _ (frame_orth _ _)
  cases r
  · exact core_sharp _ _ _ _ _
  · exact sharp_neg (core_sharp _ _ _ _ _)

theorem frame_cont (r : Bool) (i j : Four) : Continuous fun x => frame r x i j := by
  cases r <;> simp only [frame,Matrix.of_apply,chip,slot,Bool.false_eq_true,ite_false,ite_true,
    tag,circle] <;> fun_prop

theorem block_cont (r : Bool) (ω p q : ℝ) (b : Bool) (i j : Four) :
    Continuous fun x => block r ω x p q b i j := by
  have hh (k l : Four) : Continuous fun x => choose r (core ω x p q) b k l := by
    cases r
    · exact core_cont _ _ _ _ _ _
    · exact (core_cont _ _ _ _ _ _).neg
  have hu := frame_cont r
  simp only [block,Matrix.mul_apply,Matrix.conjTranspose_apply]
  fun_prop

theorem block_entry (r : Bool) (ω x p q : ℝ) (b : Bool) (i j : Four) :
    form (block r ω x p q b) (chip (slot r x i)) (chip (slot r x j)) =
      choose r (core ω x p q) b i j :=
  form_rotated _ (frame_orth r x) i j

theorem forward (ω x t p q : ℝ) (i j : Four)
    (hi : slot false x i = t) (hj : slot false x j = t+1) :
    pay ω t (chip t) (chip (t+1)) (block false ω x p q) =
      response ω t (core ω x p q) i j := by
  conv_lhs => arg 3; rw [← hi]
  conv_lhs => arg 4; rw [← hj]
  simp only [pay,bellExpr,block_entry,choose,Bool.false_eq_true,ite_false,response]

theorem backward (ω x t p q : ℝ) (i j : Four)
    (hi : slot true x i = -t+1) (hj : slot true x j = -t) :
    pay ω (-t) (chip (-t)) (chip (-t+1)) (block true ω x p q) =
      response ω t (core ω x p q) i j := by
  conv_lhs => arg 3; rw [← hj]
  conv_lhs => arg 4; rw [← hi]
  simp only [pay,bellExpr,block_entry,choose,ite_true,Bool.not_true,Bool.not_false,
    Matrix.neg_apply,response,rot_swap,neg_neg]
  congr 3
  ring

end Mediation.Ridge
