import Mediation.KrylovReduction

/-! A finite partition at a controlled scale. One of more than N²
disjoint dyadic intervals contains no pair distance. The resulting
near relation is transitive, with a uniform lower separation. -/

noncomputable section
namespace Mediation.Krylov
open Finset
set_option maxHeartbeats 2200000

variable {n : ℕ} {a : Points n} {δ : ℝ}

def gap (n : ℕ) (δ : ℝ) := δ / 2^((n+1)^2+1)

theorem gap_pos (n : ℕ) (hd : 0 < δ) : 0 < gap n δ := by unfold gap; positivity

theorem dyadic_gap (a : Points n) (hd : 0 < δ) :
    ∃ r : ℝ, gap n δ ≤ r ∧ 2*r ≤ δ ∧
      ∀ i j, ‖a i - a j‖ ≤ r ∨ 2*r < ‖a i - a j‖ := by
  let m := (n+1)^2
  let R (k : Fin (m+1)) := δ / 2^(k.val+1)
  have hlo (k : Fin (m+1)) : gap n δ ≤ R k := by
    exact div_le_div_of_nonneg_left hd.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (show k.val+1 ≤ m+1 by omega))
  have hhi (k : Fin (m+1)) : 2*R k ≤ δ := by
    unfold R
    rw [pow_succ]
    field_simp
    exact one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hlt (k l : Fin (m+1)) (h : k < l) : 2 * R l ≤ R k := by
    unfold R
    rw [pow_succ _ l.val,show 2 * (δ / (2 ^ l.val * 2)) = δ / 2 ^ l.val by field_simp]
    exact div_le_div_of_nonneg_left hd.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (show k.val+1 ≤ l.val from h))
  by_contra h
  have hh (k : Fin (m+1)) : ∃ p : Idx n × Idx n,
      R k < ‖a p.1-a p.2‖ ∧ ‖a p.1-a p.2‖ ≤ 2*R k := by
    by_contra he
    apply h
    refine ⟨R k,hlo k,hhi k,fun i j => ?_⟩
    exact or_iff_not_imp_left.mpr fun h' => lt_of_not_ge
      (fun h'' => he ⟨(i,j),not_le.mp h',h''⟩)
  choose p hp using hh
  have hne (k l : Fin (m+1)) (h : k < l) : p k ≠ p l := by
    intro he
    have hh := (hp k).1
    rw [he] at hh
    exact (not_lt.mpr ((hp l).2.trans (hlt k l h))) hh
  have hinj : Function.Injective p := by
    intro k l he
    exact le_antisymm (le_of_not_gt fun h => hne l k h he.symm)
      (le_of_not_gt fun h => hne k l h he)
  have hc := Fintype.card_le_of_injective p hinj
  simp [Idx,m,pow_two] at hc

structure Partition (a : Points n) (δ : ℝ) (S : Idx n → Finset (Idx n)) : Prop where
  center : ∀ i, i ∈ S i
  proper : ∀ i, ∃ j, j ∉ S i
  same : ∀ i j, j ∈ S i → S i = S j
  near : ∀ i j, j ∈ S i → ‖a j-a i‖ ≤ δ
  far : ∀ i j l, j ∈ S i → l ∉ S i → gap n δ ≤ ‖a j-a l‖

theorem partition (hd : 0 < δ) (hf : ¬ ∀ i, ‖a i - a 0‖ ≤ δ) :
    ∃ S, Partition a δ S := by
  obtain ⟨r,hg,hr,h⟩ := dyadic_gap a hd
  have hp := (gap_pos n hd).le.trans hg
  let S (i : Idx n) := univ.filter (fun j => ‖a j-a i‖ ≤ r)
  have hs (i j : Idx n) : j ∈ S i ↔ ‖a j-a i‖ ≤ r := by simp [S]
  have symm (i j : Idx n) (hij : j ∈ S i) : i ∈ S j :=
    (hs _ _).mpr (by rw [norm_sub_rev]; exact (hs i j).mp hij)
  have trans (i j l : Idx n) (hij : j ∈ S i) (hjl : l ∈ S j) : l ∈ S i := by
    apply (hs i l).mpr
    apply (h l i).resolve_right
    have ht := dist_triangle (a l) (a j) (a i)
    simp only [dist_eq_norm] at ht
    linarith only [ht,(hs i j).mp hij,(hs j l).mp hjl]
  have self (i : Idx n) : i ∈ S i := (hs _ _).mpr (by simp [hp])
  refine ⟨S,self,?_,?_,?_,?_⟩
  · intro i
    by_contra he
    have hall (j : Idx n) : j ∈ S i := by_contra fun h' => he ⟨j,h'⟩
    exact hf fun j => ((hs 0 j).mp (trans 0 i j (symm _ _ (hall 0)) (hall j))).trans
      (by linarith)
  · intro i j hij
    ext l
    exact ⟨trans j i l (symm _ _ hij),trans i j l hij⟩
  · intro i j hij
    exact ((hs _ _).mp hij).trans (by linarith)
  · intro i j l hj hl
    apply hg.trans
    exact le_of_not_gt fun h' => hl (trans i j l hj ((hs _ _).mpr
      (by rw [norm_sub_rev]; exact h'.le)))

end Mediation.Krylov
