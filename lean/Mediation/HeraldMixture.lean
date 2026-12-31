import Mediation.HeraldSpectrum
import Mathlib.Analysis.Convex.Topology

/-! Appendix D, closed mixtures. A single affine matrix inequality
controls the singular limits of mixtures directly. For a state with
smallest eigenvalue μ it gives the quantitative bound C ≤ s₃ + 5μ. -/

noncomputable section
namespace Mediation.Herald
open Real Set Mediation.Limits Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2600000

abbrev Output := PairMatrix × ℝ × ℝ

def endpoints : Set Output := {u | u.1.PosSemidef ∧ u.1.trace = 1 ∧
  (u.2.1,u.2.2,u.1.det.re) ∈ closure branches}

def envelope : Set Output := {u | 2*u.2.2 ≤ u.2.1} ∩ ({u | u.2.1 ≤ s4} ∩
  {u | ((u.2.1-s3)/5) • (1 : PairMatrix) ≤ u.1})

theorem envelope_closed : IsClosed envelope :=
  (isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))

theorem envelope_convex : Convex ℝ envelope := by
  rintro ⟨A,c,n⟩ ⟨hn : 2*n ≤ c,hc : c ≤ s4,ha : ((c-s3)/5) • (1 : PairMatrix) ≤ A⟩
    ⟨B,d,m⟩ ⟨hm : 2*m ≤ d,hd : d ≤ s4,hb : ((d-s3)/5) • (1 : PairMatrix) ≤ B⟩
    a b ap bp sum
  change 2*(a*n+b*m) ≤ a*c+b*d ∧ a*c+b*d ≤ s4 ∧
    ((a*c+b*d-s3)/5) • (1 : PairMatrix) ≤ a • A + b • B
  refine ⟨by linarith only [mul_le_mul_of_nonneg_left hn ap,mul_le_mul_of_nonneg_left hm bp],
    by linarith only [mul_le_mul_of_nonneg_left hc ap,mul_le_mul_of_nonneg_left hd bp,
      congrArg (fun r : ℝ => r*s4) sum],?_⟩
  rw [Matrix.le_iff] at ha hb ⊢
  have p := (ha.smul ap).add (hb.smul bp)
  rw [smul_sub,smul_sub,smul_smul,smul_smul,sub_add_sub_comm,← add_smul] at p
  rw [show (a*c+b*d-s3)/5 = a*((c-s3)/5) + b*((d-s3)/5) by
    linear_combination s3/5*sum]
  exact p

theorem affine_bound : closedConvexHull ℝ endpoints ⊆ envelope := by
  apply closedConvexHull_min _ envelope_convex envelope_closed
  rintro ⟨A,c,n⟩ ⟨ha,ht,h⟩
  obtain ⟨u,v,_⟩ := closure_upper h
  exact ⟨u,v,branch_floor ha ht h⟩

/-- Only convexity of the two scores is needed. The closure is taken
jointly in the density matrix and the branch-averaged scores. -/
def Mixture (A : PairMatrix) (c n : ℝ) : Prop :=
  ∃ C N, (A,C,N) ∈ closedConvexHull ℝ endpoints ∧ c ≤ C ∧ n ≤ N

theorem mixture_upper {A : PairMatrix} {c n : ℝ} (h : Mixture A c n) :
    c ≤ s4 ∧ n ≤ s4/2 ∧ ((c-s3)/5) • (1 : PairMatrix) ≤ A ∧
      ((2*n-s3)/5) • (1 : PairMatrix) ≤ A := by
  obtain ⟨C,N,h',hc,hn⟩ := h
  obtain ⟨w : 2*N ≤ C,u : C ≤ s4,v : ((C-s3)/5) • (1 : PairMatrix) ≤ A⟩ :=
    affine_bound h'
  have step (q : ℝ) (hq : q ≤ C) : ((q-s3)/5) • (1 : PairMatrix) ≤ A := by
    refine le_trans ?_ v
    rw [Matrix.le_iff,← sub_smul]
    exact Matrix.PosSemidef.one.smul (by linarith only [hq])
  exact ⟨hc.trans u,by linarith only [hn,w,u],step c hc,step (2*n) (by linarith only [hn,w])⟩

theorem singular_mixture {A : PairMatrix} {c n : ℝ} (h : Mixture A c n)
    (singular : A.det=0) : c ≤ s3 ∧ n ≤ s3/2 := by
  have step (q : ℝ) (hq : ((q-s3)/5) • (1 : PairMatrix) ≤ A) : q ≤ s3 := by
    by_contra! h'
    have hp : 0 < (q-s3)/5 := by linarith only [h']
    have pd := (Matrix.PosDef.one.smul hp).add_posSemidef (Matrix.le_iff.mp hq)
    rw [add_sub_cancel] at pd
    exact pd.posSemidef.posDef_iff_det_ne_zero.mp pd singular
  obtain ⟨_,_,u,v⟩ := mixture_upper h
  exact ⟨step c u,by linarith only [step (2*n) v]⟩

end Mediation.Herald
