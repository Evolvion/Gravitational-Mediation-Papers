import Mediation.Detector
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fin.VecNotation

/-! Paper III, three-choice Gaussian protocol. All phases below are the
standard characters on (ℤ/3)². An entry e denotes the ordered pair of
branch labels (row, column). No numerical trigonometry is used. -/

noncomputable section
namespace Mediation.Probe
open scoped ComplexConjugate
open Finset AddChar ZMod
set_option maxHeartbeats 3200000

abbrev Site := ZMod 3
abbrev Label := Site × Site
abbrev Entry := Label × Label

def a : Label := (1,0)
def b : Label := (0,1)
def d : Label := (1,1)
def p : Label := (1,2)
def q : Label := (2,1)

def wave (i s : Label) : ℂ := stdAddChar (i.1*s.1 + i.2*s.2)
def atom (i j : Label) (e : Entry) := wave i e.1 * wave j e.2

@[simp] theorem wave_zero (s : Label) : wave 0 s = 1 := by simp [wave]

theorem wave_mul (i j s : Label) : wave i s * wave j s = wave (i+j) s := by
  simp only [wave, ← map_add_eq_mul, Prod.fst_add, Prod.snd_add]
  congr 1
  ring

@[simp] theorem wave_conj (i s : Label) : conj (wave i s) = wave (-i) s := by
  simp only [wave, Prod.fst_neg,Prod.snd_neg,neg_mul, ← neg_add, stdAddChar_apply,
    map_neg_eq_inv]
  rw [← Circle.coe_inv_eq_conj]
  rfl

theorem wave_sum (i : Label) : ∑ s, wave i s = if i = 0 then 9 else 0 := by
  have one (k : Site) : ∑ s, stdAddChar (k*s) = if k = 0 then 3 else 0 := by
    split_ifs with h
    · simp [h,ZMod.card]
    · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar 3 h)
  simp only [wave, Fintype.sum_prod_type, map_add_eq_mul, ← mul_sum, ← sum_mul, one]
  simp only [Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
  split_ifs <;> norm_num <;> tauto

theorem atom_mul (i j k l : Label) (e : Entry) :
    atom i j e * atom k l e = atom (i+k) (j+l) e := by
  rw [atom,atom,atom,← wave_mul, ← wave_mul]
  ring

@[simp] theorem atom_conj (i j : Label) (e : Entry) :
    conj (atom i j e) = atom (-i) (-j) e := by simp [atom]

theorem atom_sum (i j : Label) :
    ∑ e, atom i j e = (if i=0 then (9:ℂ) else 0)*(if j=0 then (9:ℂ) else 0) := by
  rw [Fintype.sum_prod_type]
  simp only [atom,← mul_sum,← sum_mul,wave_sum]

/-- Pull the symmetrized coherence and the four lost populations back to the branches.
Here u = exp(-i φ). The factor 18 includes Fourier normalization and the half. -/
def weight (u : ℂ) (e : Entry) :=
  (u*atom (-d) 0 e + conj u*atom 0 d e - atom (-a) a e - atom (-b) b e -
    atom (-p) p e - atom (-q) q e) / 18

def delta (i j : Label) : ℂ := if i=j then 1 else 0

def coeff (u : ℂ) (i j : Label) :=
  u * delta i d * delta j 0 + conj u * delta i 0 * delta j (-d)
  - delta i a * delta j (-a) - delta i b * delta j (-b)
  - delta i p * delta j (-p) - delta i q * delta j (-q)

theorem product_sum (k l i j : Label) :
    ∑ e, atom k l e * atom i j e = 81 * delta i (-k) * delta j (-l) := by
  simp only [atom_mul, atom_sum, add_eq_zero_iff_neg_eq, delta]
  simp only [eq_comm (a := -k), eq_comm (a := -l)]
  split_ifs <;> norm_num

theorem coefficient (u : ℂ) (i j : Label) :
    ∑ e, weight u e * atom i j e = 9/2 * coeff u i j := by
  simp only [weight,div_mul_eq_mul_div,sub_mul,add_mul,mul_assoc,← sum_div,
    sum_sub_distrib,sum_add_distrib,← mul_sum,product_sum,neg_neg,neg_zero,coeff]
  ring

end Mediation.Probe
