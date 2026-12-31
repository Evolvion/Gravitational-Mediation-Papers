import Mathlib.Data.Nat.Sqrt

/-! Natural square roots for kernel reduction at the matrix corners.
The bounded trial is only a guess. The final two comparisons are exact
at all sizes, with an ordinary natural square root as fallback.
Direct natural-number operations keep large lattice checks inexpensive. -/

namespace Mediation.Planes

def rootGuess (n : ℕ) : ℕ :=
  let i₁ := bif Nat.ble (Nat.pow 4 128) n then 128 else 0
  let i₂ := bif Nat.ble (Nat.pow 4 (i₁.add 64)) n then i₁.add 64 else i₁
  let i₃ := bif Nat.ble (Nat.pow 4 (i₂.add 32)) n then i₂.add 32 else i₂
  let i₄ := bif Nat.ble (Nat.pow 4 (i₃.add 16)) n then i₃.add 16 else i₃
  let i₅ := bif Nat.ble (Nat.pow 4 (i₄.add 8)) n then i₄.add 8 else i₄
  let i₆ := bif Nat.ble (Nat.pow 4 (i₅.add 4)) n then i₅.add 4 else i₅
  let i₇ := bif Nat.ble (Nat.pow 4 (i₆.add 2)) n then i₆.add 2 else i₆
  let i₈ := bif Nat.ble (Nat.pow 4 (i₇.add 1)) n then i₇.add 1 else i₇
  let x := Nat.pow 2 (i₈.add 1)
  let a := (x.add (n.div x)).div 2
  let b := (a.add (n.div a)).div 2
  let c := (b.add (n.div b)).div 2
  let d := (c.add (n.div c)).div 2
  let e := (d.add (n.div d)).div 2
  let f := (e.add (n.div e)).div 2
  let g := (f.add (n.div f)).div 2
  let y := (g.add (n.div g)).div 2
  bif Nat.ble (y.mul y) n then y else y.sub 1

def fastRoot (n : ℕ) : ℕ :=
  let z := rootGuess n
  bif Nat.ble (z.mul z) n && Nat.ble (n.add 1) ((z.add 1).mul (z.add 1)) then z else Nat.sqrt n

theorem fastRoot_eq (n : ℕ) : fastRoot n = Nat.sqrt n := by
  unfold fastRoot
  dsimp only
  rw [Bool.cond_eq_ite]
  split
  · rename_i h
    apply Nat.eq_sqrt.mpr
    simp only [Bool.and_eq_true,Nat.ble_eq] at h
    exact h
  · rfl

end Mediation.Planes
