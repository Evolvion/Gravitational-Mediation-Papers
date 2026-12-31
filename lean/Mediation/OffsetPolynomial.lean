import Mediation.OffsetCheck

/-! Polynomial of a rounded integer array, including the zero extension
at both ends used for the two difference bounds. -/

noncomputable section
namespace Mediation.Planes.Offset
open Finset
set_option maxHeartbeats 2600000

def series (v : List ℤ) (z : ℂ) := ∑ i : Fin v.length, (v[i.val]:ℂ) * z^i.val

theorem series_cons (u : ℤ) (v : List ℤ) (z : ℂ) :
    series (u::v) z = u + z * series v z := by
  change (∑ i : Fin (v.length+1), ((u::v)[i.val]:ℂ) * z^i.val) = _
  rw [Fin.sum_univ_succ,series,mul_sum]
  simp only [Fin.val_zero,List.getElem_cons_zero,pow_zero,mul_one,Fin.val_succ,
    List.getElem_cons_succ,pow_succ']
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem series_nil (z : ℂ) : series [] z = 0 := by simp [series]

theorem series_zip (v : List ℤ) (z : ℂ) (u : ℤ) :
    series ((v ++ [0]).zipWith (· - ·) (u::v)) z = (1-z)*series v z - u := by
  induction v generalizing u with
  | nil => simp [series_cons,series_nil]
  | cons h t ih =>
    rw [List.cons_append,List.zipWith_cons_cons,series_cons,series_cons,ih]
    push_cast
    ring

theorem series_diff (v : List ℤ) (z : ℂ) :
    series (diff v) z = (1-z)*series v z := by
  rw [diff,series_zip,Int.cast_zero,sub_zero]

theorem mass_nonneg (v : List ℤ) : 0 ≤ mass v := by
  induction v with
  | nil => simp [mass]
  | cons h t ih =>
    rw [mass,List.map_cons,List.sum_cons]
    exact add_nonneg (abs_nonneg _) ih

theorem series_bound (v : List ℤ) {z : ℂ} (hz : ‖z‖ = 1) : ‖series v z‖ ≤ (mass v:ℝ) := by
  induction v with
  | nil => simp [mass,series_nil]
  | cons h t ih =>
    rw [series_cons,show mass (h::t) = |h| + mass t by simp [mass]]
    apply (norm_add_le _ _).trans
    rw [norm_mul,hz,one_mul,Int.cast_add,Int.cast_abs,← Real.norm_eq_abs]
    simpa using add_le_add_right ih ‖(h:ℂ)‖

theorem sum_full {α : Type*} [AddCommMonoid α] (v : List α) :
    v.sum = ∑ i : Fin v.length, v[i.val] := by
  induction v with
  | nil => simp
  | cons h t ih =>
    change _ = ∑ i : Fin (t.length+1), (h::t)[i.val]
    rw [List.sum_cons,Fin.sum_univ_succ,ih]
    simp

theorem moment_eq (v : List ℤ) :
    (moment v : ℝ) = ∑ i : Fin v.length, |(v[i.val]:ℝ)| *
      ((i.val:ℝ)-(v.length/2:ℕ))^2 := by
  rw [moment,sum_full]
  rw [Int.cast_sum]
  apply sum_equiv (finCongr (List.length_mapIdx (l:=v) (f:=fun i x =>
    |x| * ((i:ℤ)-(v.length/2:ℕ))^2))) (fun _ => by simp)
  intro i _
  rw [List.getElem_mapIdx]
  push_cast
  rfl

theorem sample_eq (lo hi : ℤ) (A : ℤ → ℤ) (z : ℂ) :
    series (sample lo hi A) z =
      ∑ j ∈ Ico lo hi, (A j:ℂ) * z ^ (j-lo).toNat := by
  rw [series]
  have hl : (sample lo hi A).length = (hi-lo).toNat := by simp [sample]
  apply sum_bij (fun i _ => lo+(i.val:ℤ))
  · intro i _
    have := i.isLt
    rw [mem_Ico]
    omega
  · intro i _ j _ he
    exact Fin.ext (by omega)
  · intro j hj
    rw [mem_Ico] at hj
    exact ⟨⟨(j-lo).toNat,by omega⟩,mem_univ _,by dsimp; omega⟩
  · intro i _
    simp only [sample,List.getElem_map,List.getElem_range,add_sub_cancel_left,
      Int.toNat_natCast]

end Mediation.Planes.Offset
