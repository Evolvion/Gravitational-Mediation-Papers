import Mediation.PlaneCheck
import Mediation.TripleNat

noncomputable section
namespace Mediation.Planes
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000
open Mediation.Twin Mediation.Ridge

/-! Scales and directed rounding for a single integer triple. -/

namespace TripleNat
open Mediation.Cell (pop)
variable {u : TripleNat} {Q a b E H : ℕ} {q : ℝ}

def unit (Q a b : ℕ) : ℝ := ((a:ℝ)+b)*Q

def realize (u : TripleNat) (Q a b : ℕ) : Triple :=
  ⟨(u.l:ℝ)/Q,(u.r:ℝ)/Q,(u.c:ℝ)/unit Q a b,(u.d:ℝ)/unit Q a b,(u.α:ℝ)/Q⟩

structure Sound (u : TripleNat) (Q a b E H : ℕ) (q : ℝ) : Prop where
  active : u.realize Q a b = Triple.empty ∨ (u.realize Q a b).Active q
  base : (u.realize Q a b).base q (E/Q:ℝ) ≤ ((u.out Q a b E H).base : ℝ)/unit Q a b
  Z : ((u.out Q a b E H).Z : ℝ)/unit Q a b ≤ (u.realize Q a b).Z q
  Y : (u.realize Q a b).Y q (E/Q:ℝ) ≤ ((u.out Q a b E H).Y : ℝ)/unit Q a b
  D : (u.realize Q a b).D q (E/Q:ℝ) ≤ ((u.out Q a b E H).D : ℝ)/unit Q a b
  C₁ : ((u.out Q a b E H).C₁ : ℝ)/unit Q a b ≤ (u.realize Q a b).C₁ q
  C₂ : ((u.out Q a b E H).C₂ : ℝ)/unit Q a b ≤ (u.realize Q a b).C₂ q
  O : |(u.realize Q a b).O q (E/Q:ℝ) - ((u.out Q a b E H).O : ℝ)/Q| ≤ 1/(Q:ℝ)

theorem ceil_ge (n d : ℕ) : (n:ℝ)/d ≤ (ceil n d:ℝ) := by
  by_cases hd : d=0
  · simp [hd,ceil]
  have hp := Nat.pos_of_ne_zero hd
  rw [div_le_iff₀ (by positivity)]
  have he := Nat.lt_mul_div_succ (n+(d-1)) hp
  rw [Nat.mul_add,Nat.mul_one,mul_comm d] at he
  unfold ceil
  exact_mod_cast (by omega : n ≤ (n+(d-1))/d*d)

theorem floor_cost (n d : ℕ) : (n:ℝ)/d ≤ ((n/d:ℕ):ℝ) + 1 := by
  by_cases hd : d=0
  · simp [hd]
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ n (Nat.pos_of_ne_zero hd)).le

theorem diff_eq (x y : ℕ) : (diff x y:ℝ) = |(x:ℝ)-y| := by
  rcases le_total x y with h|h
  · rw [diff,Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  rw [diff,Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg
    (sub_nonneg.mpr (by exact_mod_cast h))]

theorem empty_realize (Q a b : ℕ) (hq : 0 < Q) : (empty Q).realize Q a b = Triple.empty := by
  simp [empty,realize,Triple.empty,hq.ne']

theorem empty_output (Q a b E H : ℕ) :
    (empty Q).out Q a b E H = ⟨0,0,0,0,0,0,0⟩ := by
  simp [empty,out,ceil,x,y,s,t,T,Tz,diff,z,delta,det,h₁,h₂,v₁,v₂,d₁,d₂,W]

theorem empty_sound (hq : 0 < Q) : Sound (empty Q) Q a b E H q := by
  constructor <;> rw [empty_realize _ _ _ hq]
  · exact Or.inl rfl
  all_goals rw [empty_output]
  all_goals simp [Triple.empty,Triple.base,Triple.Z,Triple.Y,Triple.D,Triple.C₁,Triple.C₂,
    Triple.O,Triple.T,Triple.Tz,Triple.z,Triple.s,Triple.t,Triple.det]

structure Data (u : TripleNat) (Q a b : ℕ) (q : ℝ) : Prop where
  hq : 0 < Q
  ha : 0 < a
  hb : 0 < b
  hpop : pop q = (a:ℝ)/(a+b)
  hl : 0 < u.l
  hr : 0 < u.r
  hc : u.z a b ≤ u.c
  hα : Q ≤ u.α
  hd : 0 < u.det a b
  h₁ : u.d*u.y a b ≤ (u.t b+u.c)*u.x a b
  h₂ : u.d*u.x a b ≤ (u.s a+u.c)*u.y a b

end TripleNat

end Mediation.Planes
