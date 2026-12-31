import Mediation.PolynomialBudget
import Mediation.Secular

/-! Semantics of the packed polynomial evaluator. The witness is a
finite list of integer monomials with repetitions allowed. Products
use the Cartesian product of the two lists. -/

noncomputable section
namespace Mediation.ArcPoly

def Models (y : ℝ) (p : Pack) (x : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : I → ℤ) (d : I → ℕ),
    p.code = ∑ i, a i * radix ^ d i ∧ x = ∑ i, (a i:ℝ) * y ^ d i ∧
    ∑ i, |a i| ≤ p.mass

theorem constant (y : ℝ) (z : ℤ) : Models y (C z) z :=
  ⟨Unit,inferInstance,fun _ => z,fun _ => 0,by simp [C]⟩

theorem symbol (y : ℝ) : Models y Y y :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => 1,by simp [Y]⟩

variable {y u v : ℝ} {a b : Pack}

theorem Models.add (ha : Models y a u) (hb : Models y b v) : Models y (a+b) (u+v) := by
  obtain ⟨I,_,f,d,hf,hu,hm⟩ := ha
  obtain ⟨J,_,g,e,hg,hv,hn⟩ := hb
  refine ⟨I ⊕ J,inferInstance,Sum.elim f g,Sum.elim d e,?_,?_,?_⟩
  · change a.code + b.code = _
    simp [Fintype.sum_sum_type,hf,hg]
  · simp [Fintype.sum_sum_type,hu,hv]
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    exact add_le_add hm hn

theorem Models.neg (ha : Models y a u) : Models y (-a) (-u) := by
  obtain ⟨I,_,f,d,hf,hu,hm⟩ := ha
  refine ⟨I,inferInstance,fun i => -f i,d,?_,?_,?_⟩
  · change -a.code = _
    simp [hf]
  · simp [hu]
  · simp only [abs_neg]
    exact hm

theorem Models.sub (ha : Models y a u) (hb : Models y b v) : Models y (a-b) (u-v) := by
  rw [sub_eq_add_neg u v]
  exact ha.add hb.neg

theorem Models.mul (ha : Models y a u) (hb : Models y b v) : Models y (a*b) (u*v) := by
  obtain ⟨I,_,f,d,hf,hu,hm⟩ := ha
  obtain ⟨J,_,g,e,hg,hv,hn⟩ := hb
  refine ⟨I × J,inferInstance,fun z => f z.1 * g z.2,fun z => d z.1 + e z.2,?_,?_,?_⟩
  · change a.code * b.code = _
    rw [hf,hg,Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  · rw [hu,hv,Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add,Int.cast_mul]
    ring
  · simp only [Fintype.sum_prod_type,abs_mul,← Finset.mul_sum,← Finset.sum_mul]
    exact mul_le_mul hm hn (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      ((Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hm)

theorem Models.pow (ha : Models y a u) (n : ℕ) : Models y (raised a n) (u^n) := by
  induction n with
  | zero => simpa [raised] using constant y 1
  | succ n ih => rw [raised,pow_succ]; exact ih.mul ha

theorem Models.square (ha : Models y a u) : Models y (square a) (u^2) := by
  rw [sq]
  exact ha.mul ha

theorem total_models {f : ℕ → Pack} {g : ℕ → ℝ} (n : ℕ)
    (h : ∀ i < n, Models y (f i) (g i)) :
    Models y (total f n) (∑ i ∈ Finset.range n, g i) := by
  induction n with
  | zero => simpa [total] using constant y 0
  | succ n ih =>
    rw [total,Finset.sum_range_succ]
    exact (ih fun i hi => h i (by omega)).add (h _ (by omega))

end Mediation.ArcPoly
