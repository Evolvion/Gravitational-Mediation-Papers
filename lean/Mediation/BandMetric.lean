import Mediation.BandNodes
import Mediation.ScalarData
import Mediation.TripleRoot

/-! The scalar metric may be chosen freely provided every entry is
strictly positive. The pointwise version needs at most two preliminary
iterations on this partition, avoiding recursive array indexing. -/

namespace Mediation.Band
open Mediation.Planes

structure Proposal where
  n : ℤ
  F : ℤ → ℕ
  a : ℕ
  b : ℕ
  A : ℕ

namespace Proposal
variable (s : Proposal)

def init (j : ℤ) := max 1 (((s.a.mul (s.F j)).add
  (s.b.mul (s.F (j-s.n)))).div (s.a.add s.b))

def stage (t : ℤ → ℕ) (j : ℤ) : ℕ :=
  let v := s.F j
  let w := s.F (j-s.n)
  let a := s.a.mul v
  let b := s.b.mul w
  let z := (a.sub b).add (b.sub a)
  let p := s.a.add s.b
  let x := t j
  let y := t (j-s.n)
  let μ := (x.mul v).div (x.add (t (j+s.n)))
  let ν := w.sub ((y.mul w).div (y.add x))
  let zz := (z.mul z).div (p.mul p)
  max 1 (fastRoot (zz.add ((s.A.mul ((μ.mul μ).add (ν.mul ν))).div Q)))

def table : ℕ → ℤ → ℕ
  | 0 => s.init
  | k+1 => s.stage (table k)

theorem table_pos (k : ℕ) (j : ℤ) : 0 < s.table k j := by
  cases k <;> exact Nat.zero_lt_one.trans_le (le_max_left 1 _)

end Proposal

end Mediation.Band
