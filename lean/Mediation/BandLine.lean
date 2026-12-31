import Mediation.BandWeights

/-! The computable grid guard implies all analytic hypotheses for
a line. This includes the six-point halo via Cell.Weights. -/

noncomputable section
namespace Mediation.Band
open Mediation.Cell Mediation.Planes
open Real

namespace Line

structure Valid (p : Line) : Prop where
  pos : 0 < p.h
  upper : p.h ≤ 25
  npos : 0 < p.n
  mpos : 0 < p.m
  len : p.m ≤ 8192
  step : p.d ≤ 1/100
  edge : 144 ≤ (2*(p.m:ℚ)-1)^2 * p.d
  span : (2*(p.m:ℚ))^2 * p.d ≤ 200

variable {p : Line}

theorem valid (hp : p.check = true) : p.Valid := by
  rw [check,decide_eq_true_eq] at hp
  obtain ⟨a,b,c,d,e,f,g,h⟩ := hp
  exact ⟨a,b,c,d,e,f,g,h⟩

def rule (p : Line) : Rule := ⟨p.n,p.m,fun j => (p.F j:ℝ)/Q⟩

theorem off (p : Line) (j : ℤ) (hj : j ∉ indices p.m) : p.F j = 0 := by
  rw [indices,Finset.mem_Ico] at hj
  rw [F,Nodes.sample,ite_eq_right hj]

theorem Valid.dpos (h : p.Valid) : 0 < p.d := by
  have := h.npos
  exact div_pos h.pos (by positivity)

theorem Valid.weights (h : p.Valid) :
    Weights ((p.h:ℝ)/(p.rule.n:ℝ)^2) p.rule.m p.rule.F := by
  have hd : (p.h:ℝ)/(p.rule.n:ℝ)^2 = (p.d:ℝ) := by
    rw [d,rule]
    push_cast
    rfl
  rw [hd]
  have hn : (0:ℤ) < p.m := by exact_mod_cast h.mpos
  have hu : p.d ≤ 1 := h.step.trans (by norm_num)
  refine ⟨⟨Rat.cast_pos.mpr h.dpos,by exact_mod_cast hu,hn,?_⟩,
    fun j _ => div_nonneg (Nat.cast_nonneg _) Qpos.le,?_⟩
  · simpa only [rule,Int.cast_natCast,Rat.cast_mul,Rat.cast_pow,Rat.cast_sub,
      Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr h.edge
  have hl : (indices p.rule.m).card ≤ 16384 := by
    have := h.len
    rw [indices,rule,Int.card_Ico]
    dsimp
    omega
  apply (Finset.sum_le_card_nsmul _ _ (1/10^18:ℝ) (fun j hj =>
    sample_error (m := p.m) hj h.len h.dpos.le h.step h.span)).trans
  rw [nsmul_eq_mul,pad]
  linarith only [show ((indices p.m).card:ℝ) ≤ 16384 by change (indices p.m).card ≤ 16384 at hl; exact_mod_cast hl]

theorem Valid.attenuation_bound (h : p.Valid) :
    exp (-(rate:ℝ)*p.h)^2 ≤ (p.attenuation:ℝ) := by
  have hl : 0 ≤ 2*rate*p.h/8 := by have := h.pos; unfold rate; positivity
  have hu : 2*rate*p.h/8 ≤ 1 := by unfold rate;linarith only [h.upper]
  have he := (seed_bounds hl hu).2
  unfold fraction at he
  rw [← add_div] at he
  have hn : exp (-(rate:ℝ)*p.h)^2 = exp (-((2*rate*p.h/8:ℚ):ℝ))^8 := by
    rw [← exp_nat_mul,← exp_nat_mul]
    push_cast
    ring_nf
  rw [hn,attenuation]
  push_cast
  push_cast at he
  exact pow_le_pow_left₀ (exp_pos _).le he _

end Line

end Mediation.Band
