import Mediation.Polygon

/-! Local reset on any two rings. The branch numbered zero transmits
indices zero and one coherently. Every index other than zero or one
has its own reset operator. The branch numbered one is identically zero. -/

noncomputable section
namespace Mediation.RingProbe
open scoped Matrix ComplexOrder ComplexConjugate
open Finset Matrix Mediation.Field
set_option maxHeartbeats 2300000
variable {k l : ℕ}

def address (r : Site k) (i : Bit) : Site k := if i=0 then r else 1

def mask (r : Site k) (i : Bit) : ℂ :=
  if i=0 then if r=1 then 0 else 1 else if r=0 then 1 else 0

def source (z : Label k l) (i : Bit × Bit) : Label k l :=
  (address z.1 i.1,address z.2 i.2)

def keep (z : Label k l) (i : Bit × Bit) : ℂ :=
  mask z.1 i.1 * mask z.2 i.2

def outcome (Y : Sq (Label k l)) (z : Label k l) : Pair Bit Bit :=
  Matrix.diagonal (keep z) * Y.submatrix (source z) (source z) *
    (Matrix.diagonal (keep z))ᴴ

def decode (Y : Sq (Label k l)) := ∑ z, outcome Y z

theorem decode_positive {Y : Sq (Label k l)} (h : Y.PosSemidef) : (decode Y).PosSemidef :=
  Matrix.posSemidef_sum _ fun _ _ => (h.submatrix _).mul_mul_conjTranspose_same _

theorem outcome_entry (Y : Sq (Label k l)) (z : Label k l) (i j : Bit × Bit) :
    outcome Y z i j = keep z i * Y (source z i) (source z j) * conj (keep z j) := by
  rw [outcome,Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp

theorem coherence (Y : Sq (Label k l)) :
    decode Y (0,0) (1,1) = Y (0,0) (1,1) := by
  rw [decode,Matrix.sum_apply,Fintype.sum_prod_type]
  trans ∑ r : Site k, ∑ s : Site l, if r=0 then (if s=0 then Y (0,0) (1,1) else 0) else 0
  · apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    rw [outcome_entry]
    simp only [keep,mask,source,address]
    split_ifs <;> simp_all [site_one_ne_zero,(site_one_ne_zero k).symm,(site_one_ne_zero l).symm]
  · simp

theorem total_at_one (f : Site k → ℂ) :
    (∑ i, if i=1 then 0 else f i) = (∑ i, f i) - f 1 := by
  have he (i : Site k) : (if i=1 then 0 else f i) = f i - if i=1 then f i else 0 := by
    split <;> simp
  simp [he,sum_sub_distrib]

theorem zero_one (Y : Sq (Label k l)) :
    decode Y (0,1) (0,1) = (∑ r, Y (r,1) (r,1)) - Y (1,1) (1,1) := by
  rw [decode,Matrix.sum_apply,Fintype.sum_prod_type]
  trans ∑ r : Site k, ∑ s : Site l, if r=1 then 0 else if s=0 then Y (r,1) (r,1) else 0
  · apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    rw [outcome_entry]
    simp only [keep,mask,source,address]
    split_ifs <;> simp_all
  · simp [sum_ite_irrel,total_at_one]

theorem one_zero (Y : Sq (Label k l)) :
    decode Y (1,0) (1,0) = (∑ s, Y (1,s) (1,s)) - Y (1,1) (1,1) := by
  rw [decode,Matrix.sum_apply,Fintype.sum_prod_type]
  trans ∑ r : Site k, ∑ s : Site l, if r=0 then (if s=1 then 0 else Y (1,s) (1,s)) else 0
  · apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    rw [outcome_entry]
    simp only [keep,mask,source,address]
    split_ifs <;> simp_all
  · simp [sum_ite_irrel,total_at_one]

theorem one_one (Y : Sq (Label k l)) : decode Y (1,1) (1,1) = Y (1,1) (1,1) := by
  rw [decode,Matrix.sum_apply,Fintype.sum_prod_type]
  trans ∑ r : Site k, ∑ s : Site l, if r=0 then (if s=0 then Y (1,1) (1,1) else 0) else 0
  · apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    rw [outcome_entry]
    simp only [keep,mask,source,address]
    split_ifs <;> simp_all
  · simp

theorem zero_zero (Y : Sq (Label k l)) :
    decode Y (0,0) (0,0) = Y.trace - (∑ r, Y (r,1) (r,1)) -
      (∑ s, Y (1,s) (1,s)) + Y (1,1) (1,1) := by
  rw [decode,Matrix.sum_apply,Fintype.sum_prod_type]
  trans ∑ r : Site k, ∑ s : Site l, if r=1 then 0 else if s=1 then 0 else Y (r,s) (r,s)
  · apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    rw [outcome_entry]
    simp only [keep,mask,source,address]
    split_ifs <;> simp_all
  · simp [sum_ite_irrel,total_at_one,Matrix.trace,Fintype.sum_prod_type,sum_sub_distrib]
    ring

theorem decode_trace (Y : Sq (Label k l)) : (decode Y).trace = Y.trace := by
  rw [Matrix.trace,Fintype.sum_prod_type]
  simp only [Bit,Fin.sum_univ_two,Matrix.diag_apply,zero_zero,zero_one,one_zero,one_one]
  ring

end Mediation.RingProbe
