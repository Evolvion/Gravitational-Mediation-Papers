import Mediation.RawExclusion

/-! Embed the explicit two-by-three violation in the same class of raw
experiments used by the threshold theorem, for every C ≥ 1. -/

noncomputable section
namespace Mediation.Overlap
open scoped Matrix ComplexOrder ComplexConjugate
open Matrix Mediation.Field Real
set_option maxHeartbeats 4200000

def liftReal {n : ℕ} (T : Fin n → Fin n → ℝ) : Sq (Fin n) :=
  Matrix.of fun i j => (T i j : ℂ)

theorem lift_binary {n : ℕ} {T : Fin n → Fin n → ℝ} (h : Bell.Binary T) : Binary (liftReal T) := by
  apply observable
  · apply Matrix.IsHermitian.ext
    intro i j
    simp [liftReal,h.1 j i]
  · ext i j
    simp only [Matrix.mul_apply,liftReal,of_apply,← Complex.ofReal_mul,← Complex.ofReal_sum,h.2,
      Matrix.one_apply]
    split <;> simp

def pure (a b t : ℝ) : Pair (Fin 2) (Fin 3) :=
  Matrix.of fun s r => (Bell.amp a b t s.1 s.2:ℂ)*Bell.amp a b t r.1 r.2

theorem product (a b t : ℝ) : Separable (pure a b t) := by
  let A (i : Fin 2) := (![a,b] i:ℂ)
  let B (i : Fin 3) := (![a,b*t,b*t] i:ℂ)
  refine ⟨1,fun _ => vecMulVec A (star A),fun _ => vecMulVec B (star B),
    fun _ => posSemidef_vecMulVec_self_star _,fun _ => posSemidef_vecMulVec_self_star _,?_⟩
  intro i j k l
  simp [pure,Bell.amp,A,B,vecMulVec]
  ring

theorem normalized {a b t : ℝ} (ha : a^2=1/6) (hb : b^2=5/6) (ht : 2*t^2=1) :
    (pure a b t).trace = 1 := by
  have hh := congrArg Complex.ofReal (Bell.norm_input a b t ha hb ht)
  simpa only [trace,Fintype.sum_prod_type,diag_apply,pure,of_apply,Complex.ofReal_sum,
    Complex.ofReal_mul,pow_two,Complex.ofReal_one] using hh

def trial (L δ a b t : ℝ) (ha : a^2=1/6) (hb : b^2=5/6) (ht : 2*t^2=1) : Run where
  m := 2
  n := 3
  branch := ![false,true]
  loc := fun v => if v then L else 0
  Y := Bell.byPath L δ
  input := pure a b t
  sep := product a b t
  norm := normalized ha hb ht
  A := fun i => if i then liftReal Bell.X else liftReal Bell.Z
  B := fun i => if i then liftReal (Bell.Bob t (-1)) else liftReal (Bell.Bob t 1)
  ha := by
    obtain ⟨hz,hx,_⟩ := Bell.observables t ht
    rintro (_|_)
    · exact lift_binary hz
    · exact lift_binary hx
  hb := by
    obtain ⟨_,_,hp,hm⟩ := Bell.observables t ht
    rintro (_|_)
    · exact lift_binary hp
    · exact lift_binary hm

theorem trial_score (C L δ a b t : ℝ) (ha : a^2=1/6) (hb : b^2=5/6) (ht : 2*t^2=1) :
    score (trial L δ a b t ha hb ht) C 0 = (Bell.complexScore C 1 L δ a b t).re := by
  let r := trial L δ a b t ha hb ht
  have hx : X r = Bell.ax L := by
    funext i
    fin_cases i <;> rfl
  have eq := raw_score r C 1 (by norm_num)
  rw [show C*(1/(1:ℝ)^2-1)=0 by ring] at eq
  rw [eq,Bell.complexScore]
  simp only [hx,div_one,Fintype.sum_prod_type]
  obtain ⟨hz,hz',hp,hm⟩ := Bell.observables t ht
  simp only [witness,r,trial,pure,liftReal,of_apply,Bool.false_eq_true,ite_false,ite_true,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub]
  apply congrArg Complex.re
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hz.1 k i,hz'.1 k i,hp.1 l j,hm.1 l j]

theorem win_zero {C : ℝ} (hc : 1 ≤ C) : Wins C 0 := by
  obtain ⟨j,hj⟩ := exists_nat_gt (40*C)
  have hj' : 0 < (j:ℝ) := by linarith
  let δ := √(π/j)
  have reg : Bell.Region C 1 j δ := by
    refine ⟨hc,le_rfl,hj.le,by norm_num,?_⟩
    rw [show δ^2 = π/j by exact Real.sq_sqrt (by positivity)]
    field_simp
  have ha := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/6)
  have hb := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5/6)
  have ht : 2*√(1/2)^2=1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨trial (j*δ) δ _ _ _ ha hb ht,?_⟩
  rw [trial_score]
  exact lt_of_lt_of_le ((by norm_num : (2:ℝ) < 2.03057).trans
    (Bell.complex_violation C 1 δ _ _ _ j reg ha hb (sqrt_nonneg _) ht)) (le_abs_self _)

end Mediation.Overlap
