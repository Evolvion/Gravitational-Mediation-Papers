import Mediation.BandHeight

/-! Error of each midpoint Gaussian, before multiplying by the cubic
correction. Both the base and every intermediate power round down. -/

noncomputable section
namespace Mediation.Band
open Mediation.Cell Mediation.Planes
open Real

variable {d : ℚ} {t : ℕ}

def rootValue (d : ℚ) := exp (-((d:ℝ)/4))

theorem root_power (hd : 0 ≤ d) (hu : d ≤ 1) (ht : t < 2^28) :
    fraction (raise (seed (d/4)) 28 t) ≤ rootValue d ^ t ∧
      rootValue d ^ t ≤ fraction (raise (seed (d/4)) 28 t) + 2/10^21 := by
  have hh := seed_bounds (x := d/4) (by positivity) (by linarith)
  push_cast at hh
  have hl : (0:ℝ) ≤ d := by exact_mod_cast hd
  have hb : rootValue d ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have he := raise_bounds (x := rootValue d) (exp_pos _).le hb hh 28 t ht
  exact ⟨he.1,he.2.trans (add_le_add_right (by norm_num [P]) _)⟩

theorem node_bounds (hd : 0 ≤ d) (hu : d ≤ 1) (ht : t < 2^28) :
    fraction (height d) * fraction (raise (seed (d/4)) 28 t) ≤
      √((d:ℝ)/π)*rootValue d^t ∧
    √((d:ℝ)/π)*rootValue d^t ≤
      fraction (height d) * fraction (raise (seed (d/4)) 28 t) + 2/10^19 := by
  have hl : (0:ℝ) ≤ d := by exact_mod_cast hd
  have hr : (d:ℝ) ≤ 1 := by exact_mod_cast hu
  have hx : √((d:ℝ)/π) ≤ 1 :=
    sqrt_le_one.mpr ((div_le_one pi_pos).mpr (by linarith only [hr,pi_gt_three]))
  have hy : rootValue d^t ≤ 1 := pow_le_one₀ (exp_pos _).le
    (exp_le_one_iff.mpr (by linarith))
  have hg := unit_product (fraction_nonneg _) (fraction_nonneg _)
    hx hy (height_bounds hd hu) (root_power hd hu ht)
  exact ⟨hg.1,hg.2.trans (add_le_add_right (by norm_num) _)⟩

def adjust (d : ℚ) (t : ℕ) := 1+(d:ℝ)*(1-(d:ℝ)*t/2)/3

theorem adjust_range (hd : 0 ≤ d) (hu : d ≤ 1/100) (ht : (t:ℝ)*(d:ℝ) ≤ 200) :
    0 ≤ adjust d t ∧ adjust d t ≤ 2 := by
  have hl : (0:ℝ) ≤ d := by exact_mod_cast hd
  have hr : (d:ℝ) ≤ 1/100 := by simpa using (Rat.cast_le (K := ℝ)).mpr hu
  unfold adjust
  constructor
  · linarith only [hl,hr,mul_le_mul_of_nonneg_left ht hl]
  linarith only [hr,mul_nonneg (sq_nonneg (d:ℝ)) (Nat.cast_nonneg (α := ℝ) t)]

theorem cast_a (hd : 0 ≤ d) :
    ((Nodes.make d).a:ℝ) = (d:ℝ)*(Nodes.make d).w := by
  rw [Nodes.make]
  change ((d.num.toNat:ℕ):ℝ) = (d:ℝ)*d.den
  rw [Rat.cast_def,div_mul_cancel₀ _ (by exact_mod_cast d.den_nz)]
  exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hd)

theorem cast_poly (hd : 0 ≤ d) (hu : d ≤ 1/100) (ht : (t:ℝ)*(d:ℝ) ≤ 200) :
    ((Nodes.make d).poly t:ℝ) = 6*((Nodes.make d).w:ℝ)^2*adjust d t := by
  have he : 6*((Nodes.make d).w:ℝ)^2+2*(Nodes.make d).a*(Nodes.make d).w -
      ((Nodes.make d).a:ℝ)^2*t = 6*((Nodes.make d).w:ℝ)^2*adjust d t := by
    rw [cast_a hd,adjust]
    ring
  have hn := sub_nonneg.mp
    (he.symm ▸ mul_nonneg (by positivity) (adjust_range hd hu ht).1 :
      0 ≤ 6*((Nodes.make d).w:ℝ)^2+2*(Nodes.make d).a*(Nodes.make d).w -
        ((Nodes.make d).a:ℝ)^2*t)
  have pe (v : Nodes) : v.poly t = 6*v.w^2 + 2*v.a*v.w - v.a^2*t := rfl
  rw [pe,Nat.cast_sub (by exact_mod_cast hn)]
  push_cast
  exact he

end Mediation.Band
