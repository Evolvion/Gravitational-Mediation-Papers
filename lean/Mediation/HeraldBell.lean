import Mediation.HeraldMixture
import Mediation.HeraldTargets

/-! Bell observables for the twirled endpoints. The four weights are
ordered Φ⁺, Φ⁻, Ψ⁺, Ψ⁻. We use the Bell concurrence formula and the
sum of negative parts of the partial-transpose spectrum. -/

noncomputable section
namespace Mediation.Herald
open Real Mediation.Limits Set Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 3200000

def populations (p : Plane) : Fin 4 → ℝ :=
  ![(1+p.2)/4,(1+p.2)/4,(1-p.2+2*p.1)/4,(1-p.2-2*p.1)/4]

def bell (p : Plane) : PairMatrix := Matrix.diagonal (fun i => (populations p i : ℂ))

def concurrence (p : Plane) :=
  let w := populations p
  max 0 (2*max (max (w 0) (w 1)) (max (w 2) (w 3))-1)

def negativity (p : Plane) := ∑ i, max 0 (populations p i-1/2)

def read (p : Plane) : Output := (bell p,concurrence p,negativity p)

theorem read_cont : Continuous read := by
  have cp (i : Fin 4) : Continuous (fun p => populations p i) := by
    fin_cases i <;> simp [populations] <;> fun_prop
  have cm : Continuous bell :=
    Continuous.matrix_diagonal (continuous_pi (fun i => Complex.continuous_ofReal.comp (cp i)))
  have cc : Continuous concurrence := by
    exact continuous_const.sup (((cp 0).sup (cp 1) |>.sup ((cp 2).sup (cp 3))
      |>.const_mul 2).sub continuous_const)
  have cn : Continuous negativity :=
    continuous_finsetSum _ (fun i _ => continuous_const.sup ((cp i).sub continuous_const))
  exact cm.prodMk (cc.prodMk cn)

theorem trace_one (p : Plane) : (bell p).trace = 1 := by
  rw [bell,Matrix.trace_diagonal,← Complex.ofReal_sum]
  have e : ∑ i, populations p i = 1 := by
    simp [Fin.sum_univ_four,populations]
    ring
  rw [e,Complex.ofReal_one]

theorem triplet_pop (s : ℝ) :
    populations (triplet s) = ![(1-s)/4,(1-s)/4,(1+s)/2,0] := by
  funext i
  fin_cases i <;> simp [populations,triplet] <;> ring

theorem axial_pop (s t : ℝ) :
    populations (axial (s,t)) = ![(1-s)*(1+t)/6,(1-s)*(1+t)/6,
      (1-s)*(1-2*t)/6,(1+s)/2] := by
  funext i
  fin_cases i <;> simp [populations,axial] <;> ring

theorem triplet_det (s : ℝ) : (bell (triplet s)).det = 0 := by
  simp [bell,det_diagonal,triplet_pop,Fin.prod_univ_four]

theorem triplet_read {s : ℝ} (lo : 0 ≤ s) (hi : s ≤ 1) :
    (bell (triplet s)).PosSemidef ∧ read (triplet s) = (bell (triplet s),s,s/2) := by
  have a : 0 ≤ (1-s)/4 := by linarith
  have b : 0 ≤ (1+s)/2 := by linarith
  have c : (1-s)/4 ≤ (1+s)/2 := by linarith
  have d : 0 ≤ (1+s)/2-1/2 := by linarith
  have e : (1-s)/4-1/2 ≤ 0 := by linarith
  constructor
  · rw [bell,triplet_pop,posSemidef_diagonal_iff]
    intro i
    apply RCLike.ofReal_nonneg.mpr
    fin_cases i <;> first | exact a | exact b | exact le_rfl
  · simp only [read,concurrence,negativity,triplet_pop,Fin.sum_univ_four,
      Prod.mk.injEq,true_and]
    constructor
    · change max 0 (2*max (max ((1-s)/4) ((1-s)/4)) (max ((1+s)/2) 0)-1) = s
      rw [max_self,max_eq_left b,max_eq_right c,show 2*((1+s)/2)-1=s by ring,max_eq_right lo]
    · change max 0 ((1-s)/4-1/2)+max 0 ((1-s)/4-1/2)+max 0 ((1+s)/2-1/2)+
        max 0 (0-1/2) = s/2
      rw [max_eq_left e,max_eq_right d,max_eq_left (show (0:ℝ)-1/2 ≤ 0 by norm_num)]
      ring

theorem axial_read {s t : ℝ} (lo : 0 ≤ s) (hi : s ≤ 1) (ht : t ∈ Icc (0:ℝ) (1/2)) :
    (bell (axial (s,t))).PosSemidef ∧
      read (axial (s,t)) = (bell (axial (s,t)),s,s/2) := by
  let y := (1-s)*(1+t)/6
  let z := (1-s)*(1-2*t)/6
  have p := sub_nonneg.mpr hi
  have a : 0 ≤ y := by unfold y; have h := ht.1; positivity
  have b : 0 ≤ z := div_nonneg (mul_nonneg p (by linarith only [ht.2])) (by norm_num)
  have c : y ≤ 1/2 := by unfold y; nlinarith only [lo,ht.1,ht.2]
  have d : z ≤ 1/2 := by
    unfold z
    linarith only [lo,mul_nonneg p ht.1]
  have k : 0 ≤ (1+s)/2 := by linarith
  have l : y ≤ (1+s)/2 := by linarith
  have m : z ≤ (1+s)/2 := by linarith
  constructor
  · rw [bell,axial_pop,posSemidef_diagonal_iff]
    intro i
    apply RCLike.ofReal_nonneg.mpr
    fin_cases i <;> first | exact a | exact b | exact k
  · simp only [read,concurrence,negativity,axial_pop,Fin.sum_univ_four,
      Prod.mk.injEq,true_and]
    constructor
    · change max 0 (2*max (max y y) (max z ((1+s)/2))-1) = s
      rw [max_self,max_eq_right m,max_eq_right l,show 2*((1+s)/2)-1=s by ring,max_eq_right lo]
    · change max 0 (y-1/2)+max 0 (y-1/2)+max 0 (z-1/2)+max 0 ((1+s)/2-1/2) = s/2
      rw [max_eq_left (sub_nonpos.mpr c),max_eq_left (sub_nonpos.mpr d),
        max_eq_right (show 0 ≤ (1+s)/2-1/2 by linarith)]
      ring

end Mediation.Herald
