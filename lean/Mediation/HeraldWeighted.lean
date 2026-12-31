import Mediation.HeraldRoof

/-! Bookkeeping for unnormalized pure decompositions. Scaling and
addition are explicit, with the normalization needed only at the end. -/

noncomputable section
namespace Mediation.Herald
open Matrix Set
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

def Ensemble (ρ : Native) (c : ℝ) : Prop :=
  ∃ x ∈ ensembles, ∃ t : ℝ, 0 ≤ t ∧ ρ.trace.re = t ∧ (ρ,c) = t • x

theorem Ensemble.normalize {ρ c} (h : Ensemble ρ c) (ht : ρ.trace = 1) :
    (ρ,c) ∈ ensembles := by
  obtain ⟨x,hx,t,_,rfl,e⟩ := h
  rw [ht,Complex.one_re,one_smul] at e
  exact e.symm ▸ hx

theorem Ensemble.zero : Ensemble 0 0 := by
  let A : Local := !![1,0;0,0]
  have h : mass A = 1 := by rw [mass_entries]; simp [A,Fin.sum_univ_two]
  exact ⟨_,pure_mem A h,0,le_rfl,by simp,by simp⟩

theorem Ensemble.pure (A : Local) : Ensemble (projector A) (cost A) := by
  rcases (mass_nonneg A).eq_or_lt with h|h
  · have p : projector A = 0 := (projector_pos A).trace_eq_zero_iff.mp
      (by rw [mass_trace,← h,Complex.ofReal_zero])
    have q : cost A = 0 := le_antisymm ((cost_le_mass A).trans_eq h.symm) (cost_nonneg A)
    rw [p,q]
    exact Ensemble.zero
  let t := (Real.sqrt (mass A))⁻¹
  have t2 : t^2 = (mass A)⁻¹ := by unfold t; rw [inv_pow,Real.sq_sqrt h.le]
  have b : mass (t • A) = 1 := by rw [mass_smul,t2,inv_mul_cancel₀ h.ne']
  refine ⟨_,pure_mem _ b,mass A,h.le,rfl,?_⟩
  rw [projector_smul,cost_smul,t2]
  exact Prod.ext (smul_inv_smul₀ h.ne' _).symm (mul_inv_cancel_left₀ h.ne' _).symm

theorem Ensemble.smul {ρ c t} (h : Ensemble ρ c) (ht : 0 ≤ t) :
    Ensemble (t • ρ) (t*c) := by
  obtain ⟨x,hx,v,hv,a,e⟩ := h
  refine ⟨x,hx,t*v,mul_nonneg ht hv,?_,?_⟩
  · rw [trace_smul,Complex.smul_re,smul_eq_mul,a]
  rw [← smul_smul,← e]
  rfl

theorem Ensemble.add {ρ σ c e} (h : Ensemble ρ c) (k : Ensemble σ e) :
    Ensemble (ρ+σ) (c+e) := by
  obtain ⟨x,hx,t,ht,a,m⟩ := h
  obtain ⟨y,hy,u,hu,b,n⟩ := k
  rcases (add_nonneg ht hu).eq_or_lt with z|p
  · refine ⟨x,hx,0,le_rfl,by rw [trace_add,Complex.add_re,a,b,← z],?_⟩
    change (ρ,c) + (σ,e) = _
    rw [m,n,show t=0 by linarith only [z,ht,hu],show u=0 by linarith only [z,ht,hu],
      zero_smul,zero_smul,zero_add]
  let α := t/(t+u)
  let β := u/(t+u)
  have f : α+β = 1 := by unfold α β; rw [← add_div,div_self p.ne']
  have v := (convex_convexHull ℝ pureGraph) hx hy
    (div_nonneg ht p.le) (div_nonneg hu p.le) f
  refine ⟨_,v,t+u,p.le,by rw [trace_add,Complex.add_re,a,b],?_⟩
  change (ρ,c) + (σ,e) = _
  rw [m,n,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ p.ne',mul_div_cancel₀ _ p.ne']

end Mediation.Herald
