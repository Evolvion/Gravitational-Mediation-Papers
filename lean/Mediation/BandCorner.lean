import Mediation.BandVisibility
import Mediation.ScalarVerify
import Mediation.TripleVerify

/-! A single executable test for either kind of corner. All input
requirements, including coverage and the Fourier array size, follow
from the chosen parameters and the line and corner guards. -/

noncomputable section
namespace Mediation.Band
open Mediation.Cell Mediation.Planes
open Real

namespace Corner
variable {c : Corner} {w : ℝ} {cap k : ℕ}

theorem Valid.input (h : c.Valid w) (cap k : ℕ) :
    (c.batch cap k).Input c.q (transmission c w) := by
  have hn : 0 < (c.line.n:ℤ) := by exact_mod_cast h.line.npos
  have hroot : c.E*Q ≤ c.H^2 := by
    rw [H,fastRoot_eq]; exact (Nat.lt_succ_sqrt' _).le
  refine ⟨hn,h.low,Rat.cast_pos.mpr h.pos,by change 0 < Q; decide,
    pow_pos h.p_pos 2,pow_pos (r_pos c) 2,h.population,h.live,
    hroot,h.rate_up,h.rate_cap,c.line.off,?_,?_⟩
  · exact blocks_off hn c.line.F c.a c.b c.E cap
  exact blocks_cover hn c.line.F c.a c.b c.E cap

theorem Valid.matrix_checked (h : c.Valid w) (hp : (c.batch cap k).verify = true) :
    Checked c.ω c.line.h c.line.rule.n c.line.rule.m c.line.rule.F c.q
      (transmission c w) c.I := by
  have hl : 3*(c.batch cap k).n ≤ 16384 := by
    change 3*(c.line.n:ℤ) ≤ 16384
    exact_mod_cast h.len
  intro α i d T
  exact (c.batch cap k).verify_checked (h.input cap k) rfl hl hp T

theorem Valid.scalar_input (h : c.Valid w) (k : ℕ) : (c.scalar k).Valid :=
  ⟨rfl,by change (0:ℤ) < c.line.n;exact_mod_cast h.line.npos,
    by change (0:ℤ) < c.line.m;exact_mod_cast h.line.mpos,h.p_pos,r_pos c,c.line.off,
    fun j _ => Proposal.table_pos ⟨c.line.n,c.line.F,c.a,c.b,c.start⟩ k j⟩

theorem Valid.scalar_checked (h : c.Valid w) (hp :
    (c.scalar k).verify c.ω c.line.h c.I (c.E/Q:ℚ) 256 = true) :
    Checked c.ω c.line.h c.line.rule.n c.line.rule.m c.line.rule.F c.q
      (transmission c w) c.I := by
  have he : (c.scalar k).q = (c.q:ℝ) := h.q_eq.symm
  have hc : coherenceSq (c.scalar k).q (transmission c w) ≤ ((c.E/Q:ℚ):ℝ) := by
    rw [he,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
    exact h.rate_up
  have hv : 0 < transmission c w := mul_pos h.positive (exp_pos _)
  have hh : Checked c.ω c.line.h (c.scalar k).n (c.scalar k).m (c.scalar k).F
      (c.scalar k).q (transmission c w) c.I := ScalarTest.Data.verify_checked (h.scalar_input k) h.low
    ((h.scalar_input k).coherence_pos hv) hc hp
  rw [he] at hh
  intro α i d T
  exact hh T

theorem checked (hl : c.line.Valid) (hb : w^2 ≤ (c.boost:ℝ)) (hw : 0 < w)
    (hp : c.verify cap k = true) : |transmission c w| ≤ 1 ∧
    Checked c.ω c.line.h c.line.rule.n c.line.rule.m c.line.rule.F c.q
      (transmission c w) c.I := by
  rw [verify,Bool.and_eq_true] at hp
  have h := valid hl hp.1 hb hw
  refine ⟨h.visibility,?_⟩
  by_cases hc : cap = 0
  · exact h.scalar_checked ((ite_eq_left hc).symm.trans hp.2)
  exact h.matrix_checked ((ite_eq_right hc).symm.trans hp.2)

end Corner

end Mediation.Band
