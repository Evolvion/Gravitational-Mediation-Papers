import Mediation.PolygonReset

/-! The Bell witness as a linear functional on branch kernels.
The coefficient of the squared coupling is independent of both sizes. -/

noncomputable section
namespace Mediation.RingProbe
open scoped Matrix ComplexOrder ComplexConjugate
open Finset Matrix Mediation.Field
set_option maxHeartbeats 3200000
variable {k l : ℕ}

def test (k l : ℕ) : (Entry k l → ℂ) →ₗ[ℂ] ℂ :=
  -project (0,0) (1,1) - (1/2:ℂ) •
    ((∑ r : Site k, project (r,1) (r,1)) + (∑ s : Site l, project (1,s) (1,s))
      - (2:ℂ) • project (1,1) (1,1))

theorem test_apply (f : Entry k l → ℂ) :
    test k l f = -project (0,0) (1,1) f -
    ((∑ r : Site k, project (r,1) (r,1) f) + (∑ s : Site l, project (1,s) (1,s) f)
      - 2*project (1,1) (1,1) f)/2 := by
  simp only [test,LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.smul_apply,
    LinearMap.add_apply,LinearMap.sum_apply,smul_eq_mul]
  ring

theorem test_output (f : Entry k l → ℂ) :
    excess (decode (rotate (branchState f))) (-1) = (test k l f).re := by
  rw [excess,coherence,zero_one,one_zero,test_apply]
  simp only [rotate_entry,Complex.sub_re,Complex.add_re,Complex.div_ofNat_re,Complex.neg_re,
    neg_one_mul,Complex.re_sum,Complex.mul_re]
  norm_num
  ring

theorem first_total (u v : Label k l) :
    (∑ r : Site k, project (r,1) (r,1) (atom u v)) =
    if u = -v ∧ u.2 = 1 then 1 else 0 := by
  by_cases hu : u = -v
  · subst u
    simp [project_atom,Prod.ext_iff,ite_and,eq_comm (a:=(1:Site l))]
  · rw [ite_eq_right (fun h => hu h.1)]
    apply sum_eq_zero
    intro i _
    rw [project_atom,ite_eq_right]
    exact fun h => hu (h.1.symm.trans h.2)

theorem second_total (u v : Label k l) :
    (∑ s : Site l, project (1,s) (1,s) (atom u v)) =
    if u = -v ∧ u.1 = 1 then 1 else 0 := by
  by_cases hu : u = -v
  · subst u
    simp [project_atom,Prod.ext_iff,ite_and,eq_comm (a:=(1:Site k)),sum_ite_irrel]
  · rw [ite_eq_right (fun h => hu h.1)]
    apply sum_eq_zero
    intro i _
    rw [project_atom,ite_eq_right]
    exact fun h => hu (h.1.symm.trans h.2)

theorem test_atom (u v : Label k l) :
    test k l (atom u v) =
    -(if (0,0) = u ∧ (1,1) = -v then 1 else 0) -
    ((if u = -v ∧ u.2 = 1 then 1 else 0) + (if u = -v ∧ u.1 = 1 then 1 else 0)
      - 2*(if (1,1) = u ∧ (1,1) = -v then 1 else 0))/2 := by
  rw [test_apply,first_total,second_total,project_atom,project_atom]

theorem test_diagonal (u : Label k l) :
    test k l (atom u (-u)) =
      -((if u.2 = 1 then 1 else 0) + (if u.1 = 1 then 1 else 0) -
        2*(if u.1 = 1 ∧ u.2 = 1 then 1 else 0))/2 := by
  rw [test_atom,neg_neg]
  have h : ¬((0,0) = u ∧ (1,1) = u) :=
    fun hh => site_one_ne_zero k (congrArg Prod.fst (hh.2.trans hh.1.symm))
  rw [ite_eq_right h]
  simp [Prod.ext_iff,eq_comm (a:=(1:Site k)),eq_comm (a:=(1:Site l))]
  ring

def a (k l : ℕ) : Label k l := (1,0)
def b (k l : ℕ) : Label k l := (0,1)

def mode (k l : ℕ) : Fin 4 → Label k l := ![a k l, -a k l, b k l, -b k l]

def term (i j : Label k l) :=
  atom j i - (1/2:ℂ) • (atom (i+j) 0 + atom 0 (i+j))

def exponent (k l : ℕ) (M : Probe.Moments) : Entry k l → ℂ :=
  ∑ i, ∑ j, M i j • term (mode k l i) (mode k l j)

def drift (M : Probe.Moments) := (M 1 3 + M 3 1 - M 1 0 - M 3 2)/2

theorem test_exponent (k l : ℕ) (M : Probe.Moments) :
    test k l (exponent k l M) = drift M := by
  have hx {j : ℕ} (u : Site j) : ¬(u = 0 ∧ u = 1) :=
    fun h => site_one_ne_zero j (h.2.symm.trans h.1)
  simp only [exponent,map_sum,map_smul,term,map_sub,map_add,test_atom,smul_eq_mul]
  simp [Fin.sum_univ_four,mode,a,b,Prod.ext_iff,drift,hx,site_one_ne_zero,site_minus_ne_one,
    (site_one_ne_zero k).symm,(site_one_ne_zero l).symm,(site_minus_ne_one k).symm,
    (site_minus_ne_one l).symm]
  ring

end Mediation.RingProbe
