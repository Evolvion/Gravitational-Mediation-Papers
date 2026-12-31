import Mediation.ArcRows

/-! Sum the block inequalities over the entire angular spectrum. The
finite correction keeps cosine coordinates up to the checked cutoff. -/

noncomputable section
namespace Mediation.ArcPoly
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

variable {g : Mesh} {T U : Finset ℕ} {X Z : Pattern}

def evenSlots (U : Finset ℕ) (Z : Pattern) := ∀ l ∈ U, ∀ n : ℕ, n % 2 ≠ 0 → Z l n = 0

def price (h : Valid g) (b : Bool) (U : Finset ℕ) (Z : Pattern) :=
  gamma g b * amplitude U Z +
    ∑ m ∈ Finset.range (g.J+1), retained h b m (row U Z (2*m))

def lead (h : Valid g) (T : Finset ℕ) (X : Pattern) :=
  transform 0 (disk h) (row T X 0) 0

theorem retained_sum (h : Valid g) (b : Bool) (he : evenSlots U Z) :
    HasSum (fun n => retained h b (order n) (row U Z n))
      (∑ m ∈ Finset.range (g.J+1), retained h b m (row U Z (2*m))) := by
  let f (m : ℕ) := retained h b m (row U Z (2*m))
  have hs (m : ℕ) := hasSum_ite_eq (2*m) (f m)
  apply (hasSum_sum (s := Finset.range (g.J+1))
    (f := fun m n => if n = 2*m then f m else 0) (fun m _ => hs m)).congr_fun
  intro n
  by_cases hn : n % 2 = 0
  · obtain ⟨i,rfl⟩ : ∃ i, n = 2*i := ⟨n/2, by omega⟩
    rw [order_even]
    simp only [show ∀ m : ℕ, 2*i = 2*m ↔ i = m from fun _ => by omega,Finset.sum_ite_eq]
    split
    · rfl
    rename_i hi
    rw [Finset.mem_range] at hi
    unfold retained
    exact Finset.sum_eq_zero fun j hj => ite_eq_right (by have := Finset.mem_range.mp hj;omega)
  · have hr : row U Z n = 0 :=
      Finset.sum_eq_zero fun l hl => by rw [he l hl n hn,zero_smul]
    simp [hr,retained,show ∀ m : ℕ, n ≠ 2*m from fun _ => by omega]

theorem price_series (h : Valid g) (b : Bool) (hZ : graded U Z) (he : evenSlots U Z) :
    HasSum (fun n => charge h b (order n) (row U Z n)) (price h b U Z) :=
  ((row_amplitude hZ).mul_left (gamma g b)).add (retained_sum h b he)

theorem total_square (h : Valid g) (b : Bool) (hX : graded T X) (hZ : graded U Z)
    (he : evenSlots U Z) (c : ℝ)
    (hz : b = false → rate g b 0 * lead h T X + c * lead h U Z = 0) :
    0 ≤ lambda * amplitude T X - (sign b:ℝ) * interaction (distance g) T X X +
      2*c*pair T U X Z + c^2*price h b U Z := by
  have hh := ((row_amplitude hX).mul_left lambda).sub
    ((interaction_series (distance g) T X).mul_left (sign b:ℝ))
  apply ((hh.add ((row_pair hX hZ).mul_left (2*c))).add
    ((price_series h b hZ he).mul_left (c^2))).nonneg
  intro n
  rw [← row_energy h hX]
  apply block_square
  intro hb hn
  have he : n = 0 := by unfold order at hn; omega
  subst n
  exact hz hb

end Mediation.ArcPoly
