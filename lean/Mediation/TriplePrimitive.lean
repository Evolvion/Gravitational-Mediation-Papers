import Mediation.TripleNat

/-! The seven rounded coefficients in natural-number primitives.
The formulas are definitionally equal to the arithmetic of TripleNat.out.
Explicit sharing reduces kernel work at the larger quadrature orders. -/

namespace Mediation.Planes.TripleNat
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixr:80 " ^ₙ " => Nat.pow

def pack (u : TripleNat) (Q a b E H : ℕ) : TripleOut :=
  let x := (a +ₙ b) *ₙ u.l
  let y := (a +ₙ b) *ₙ u.r
  let s := a *ₙ u.l
  let t := b *ₙ u.r
  let z := diff (a *ₙ u.r) (b *ₙ u.l)
  let T := s +ₙ t +ₙ u.c
  let Tz := s +ₙ t +ₙ z ^ₙ 2 /ₙ u.c
  let det := s *ₙ t -ₙ u.d ^ₙ 2
  let delta := det +ₙ u.c *ₙ T
  let h₁ := (t +ₙ u.c) *ₙ x -ₙ u.d *ₙ y
  let h₂ := (s +ₙ u.c) *ₙ y -ₙ u.d *ₙ x
  let v₁ := (t +ₙ u.c) *ₙ x +ₙ u.d *ₙ y
  let v₂ := (s +ₙ u.c) *ₙ y +ₙ u.d *ₙ x
  let W := h₁ *ₙ x +ₙ h₂ *ₙ y
  let center := if b *ₙ u.l ≤ a *ₙ u.r then s else t
  let d₁ := diff (x *ₙ delta) ((u.c +ₙ b *ₙ u.l -ₙ a *ₙ u.r) *ₙ v₁)
  let d₂ := diff (y *ₙ delta) ((u.c +ₙ a *ₙ u.r -ₙ b *ₙ u.l) *ₙ v₂)
  { base := ceil ((u.α ^ₙ 2 *ₙ T +ₙ Q ^ₙ 2 *ₙ (Tz +ₙ 1)) *ₙ delta +ₙ Q *ₙ E *ₙ W)
      (Q *ₙ u.α *ₙ delta)
    Z := Q *ₙ (Tz -ₙ 2 *ₙ u.d) /ₙ u.α
    Y := ceil (E *ₙ ((v₁ *ₙ x +ₙ v₂ *ₙ y) *ₙ delta +ₙ
        2 *ₙ u.c *ₙ v₁ *ₙ v₂)) (u.α *ₙ delta ^ₙ 2)
    D := ceil (H *ₙ (d₁ +ₙ d₂)) (u.α *ₙ delta)
    C₁ := Q *ₙ (u.c +ₙ z) ^ₙ 2 *ₙ det /ₙ (u.c *ₙ u.α *ₙ (det +ₙ u.c *ₙ center))
    C₂ := 4 *ₙ Q *ₙ det /ₙ (u.α *ₙ (s +ₙ t +ₙ 2 *ₙ u.d))
    O := 2 *ₙ ((u.α ^ₙ 2 -ₙ Q ^ₙ 2) *ₙ u.d *ₙ delta ^ₙ 2 +ₙ E *ₙ Q *ₙ u.c *ₙ h₁ *ₙ h₂) /ₙ
      ((a +ₙ b) *ₙ Q *ₙ u.α *ₙ delta ^ₙ 2) }

theorem pack_eq (u : TripleNat) (Q a b E H : ℕ) :
    u.pack Q a b E H = u.out Q a b E H := rfl

def validPack (u : TripleNat) (Q a b : ℕ) : Bool :=
  let x := (a.add b).mul u.l
  let y := (a.add b).mul u.r
  let s := a.mul u.l
  let t := b.mul u.r
  bif Nat.beq u.l 0 then Nat.beq u.r 0 && Nat.beq u.c 0 && Nat.beq u.d 0 && Nat.beq u.α Q
  else Nat.ble 1 u.r && Nat.ble (diff (a.mul u.r) (b.mul u.l)) u.c && Nat.ble Q u.α &&
    Nat.ble 1 ((s.mul t).sub (u.d.pow 2)) && Nat.ble (u.d.mul y) ((t.add u.c).mul x) &&
    Nat.ble (u.d.mul x) ((s.add u.c).mul y)

theorem validPack_eq (u : TripleNat) (Q a b : ℕ) :
    u.validPack Q a b = u.valid Q a b := by
  apply Bool.eq_iff_iff.mpr
  rw [validPack,valid]
  simp only [Bool.cond_eq_ite,Nat.beq_eq]
  split <;> simp only [decide_eq_true_eq,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,and_assoc]
  rfl

end Mediation.Planes.TripleNat
