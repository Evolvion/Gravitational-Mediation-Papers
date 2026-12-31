import Mediation.FockChannel

/-! Bell overlap of two arbitrary local channels on a common number-basis
matrix unit. The estimates use the arithmetic mean of the responses and
the sharper geometric mean separately. -/

noncomputable section
namespace Mediation.Fock
open scoped Matrix ComplexOrder ComplexConjugate
open Matrix Mediation.Field Finset
set_option maxHeartbeats 1500000

def contraction (X Y : Sq Bit) : ℂ := ∑ p : Bit × Bit, X p.1 p.2 * Y p.1 p.2

theorem contraction_trace (X Y : Sq Bit) : contraction X Y = (X * Yᵀ).trace := by
  simp only [contraction,Fintype.sum_prod_type,Matrix.trace,diag_apply,Matrix.mul_apply,
    transpose_apply]

theorem contraction_squared (X Y : Sq Bit) :
    ‖contraction X Y‖^2 ≤ mass X * mass Y := by
  have hh := norm_sum_le univ (fun p : Bit × Bit => X p.1 p.2 * Y p.1 p.2)
  simp only [norm_mul] at hh
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun p : Bit × Bit => ‖X p.1 p.2‖)
      (fun p => ‖Y p.1 p.2‖))

theorem contraction_arithmetic (X Y : Sq Bit) :
    2 * ‖contraction X Y‖ ≤ mass X + mass Y := by
  have h (Z : Sq Bit) : 0 ≤ mass Z := sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ (add_nonneg (h X) (h Y))
  rw [mul_pow]
  linarith only [contraction_squared X Y,sq_nonneg (mass X - mass Y)]

variable (A B : Channel)

/-- Contribution to Bell fidelity minus half the trace. -/
def term (i j : ℕ) :=
  ((contraction (A.block i j) (B.block i j)).re - if i=j then 1 else 0)/2

theorem term_symm (i j : ℕ) : term A B j i = term A B i j := by
  have hh : conj (contraction (A.block j i) (B.block j i)) =
      contraction (A.block i j) (B.block i j) := by
    simp only [contraction,map_sum,map_mul,block_flip,Fintype.sum_prod_type]
    rw [sum_comm]
  unfold term
  rw [← hh,Complex.conj_re]
  simp only [eq_comm (a:=j)]

theorem contraction_le_one (i j : ℕ) :
    ‖contraction (A.block i j) (B.block i j)‖ ≤ 1 := by
  linarith only [contraction_arithmetic (A.block i j) (B.block i j),
    mass_le_one A i j,mass_le_one B i j]

theorem term_diag (i : ℕ) : term A B i i ≤ 0 := by
  have h := (Complex.re_le_norm _).trans (contraction_le_one A B i i)
  rw [term,ite_eq_left rfl]
  linarith only [h]

theorem term_abs (i j : ℕ) : |term A B i j| ≤ 1 := by
  have hh := abs_le.mp ((Complex.abs_re_le_norm _).trans (contraction_le_one A B i j))
  rw [term,abs_le]
  split <;> constructor <;> linarith only [hh.1,hh.2]

theorem term_off {i j : ℕ} (h : i ≠ j) :
    4 * term A B i j ≤ response A i + response A j + response B i + response B j := by
  rw [term,ite_eq_right h]
  linarith only [Complex.re_le_norm (contraction (A.block i j) (B.block i j)),
    contraction_arithmetic (A.block i j) (B.block i j),mass_off A h,mass_off B h]

theorem term_geometric {i j : ℕ} (h : i ≠ j) :
    2 * term A B i j ≤ Real.sqrt ((response A i + response A j)*(response B i + response B j)) := by
  rw [term,ite_eq_right h,sub_zero,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply (Complex.re_le_norm _).trans
  apply Real.le_sqrt_of_sq_le
  apply (contraction_squared _ _).trans
  exact mul_le_mul (mass_off A h) (mass_off B h) (sum_nonneg fun _ _ => sq_nonneg _)
    (add_nonneg (response_nonneg A i) (response_nonneg A j))

/-- A vacuum basis is chosen only at Alice. Bob's vacuum state need not
be diagonal in its conjugate basis. -/
def VacuumBasis (C : Channel) : Prop :=
  C.block 0 0 0 1 = 0 ∧ vacuum C ≤ 1/2

theorem vacuum_term (ha : VacuumBasis A) :
    term A B 0 0 = -(vacuum A + vacuum B)/2 + vacuum A*vacuum B := by
  have hb : A.block 0 0 1 0 = 0 := by rw [← block_flip,ha.1,map_zero]
  simp only [term,contraction,Fintype.sum_prod_type,Bit,Fin.sum_univ_two,ha.1,hb,
    zero_mul,zero_add,add_zero,ite_true,population_real,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,sub_zero,vacuum,response]
  rw [show population A 0 0 = 1 - population A 0 1 by linarith only [population_sum A 0],
      show population B 0 0 = 1 - population B 0 1 by linarith only [population_sum B 0]]
  ring

theorem vacuum_cost (ha : VacuumBasis A) :
    term A B 0 0 ≤ -(vacuum A + vacuum B)/6 := by
  rw [vacuum_term _ _ ha]
  have h1 := mul_le_mul_of_nonneg_right ha.2 (response_nonneg B 0)
  have h2 := mul_le_mul_of_nonneg_left (response_le_one B 0) (response_nonneg A 0)
  unfold vacuum at *
  linarith only [h1,h2]

end Mediation.Fock
