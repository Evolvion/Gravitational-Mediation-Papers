import Mediation.ProbeExample

/-! Equally spaced displacement rings of independent sizes.
Parameters k and l count the choices beyond the first three. -/

noncomputable section
namespace Mediation.RingProbe
open scoped Matrix ComplexOrder ComplexConjugate
open Finset AddChar ZMod Matrix Mediation.Field
set_option maxHeartbeats 2300000

abbrev Site (k : ℕ) := ZMod (k + 3)
abbrev Label (k l : ℕ) := Site k × Site l
abbrev Entry (k l : ℕ) := Label k l × Label k l

def size (k l : ℕ) : ℝ := ((k:ℝ)+3)*((l:ℝ)+3)

theorem size_pos (k l : ℕ) : 0 < size k l := by unfold size; positivity
theorem size_ne (k l : ℕ) : (size k l : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (size_pos k l).ne'

theorem size_card (k l : ℕ) : (Fintype.card (Label k l) : ℂ) = size k l := by
  simp [size,Label,Site,ZMod.card]

variable {k l : ℕ}

theorem site_one_ne_zero (j : ℕ) : (1 : Site j) ≠ 0 := by
  let : Fact (1 < j+3) := ⟨by omega⟩
  exact one_ne_zero

theorem site_minus_ne_one (j : ℕ) : (-1 : Site j) ≠ 1 := by
  rw [Ne,ZMod.neg_one_eq_one_iff]
  omega

def wave (i s : Label k l) : ℂ :=
  stdAddChar (i.1*s.1) * stdAddChar (i.2*s.2)

def atom (i j : Label k l) (e : Entry k l) := wave i e.1 * wave j e.2

@[simp] theorem wave_zero (s : Label k l) : wave 0 s = 1 := by simp [wave]

theorem wave_mul (i j s : Label k l) : wave i s * wave j s = wave (i+j) s := by
  simp only [wave,Prod.fst_add,Prod.snd_add,add_mul,map_add_eq_mul]
  ring

@[simp] theorem wave_conj (i s : Label k l) : conj (wave i s) = wave (-i) s := by
  simp only [wave,map_mul,Prod.fst_neg,Prod.snd_neg,neg_mul,stdAddChar_apply,
    map_neg_eq_inv,← Circle.coe_inv_eq_conj]
  rfl

theorem wave_sum (i : Label k l) :
    ∑ s, wave i s = if i = 0 then (size k l : ℂ) else 0 := by
  have one {j : ℕ} (a : Site j) :
      ∑ s, stdAddChar (a*s) = if a = 0 then (↑j+3:ℂ) else 0 := by
    split_ifs with h
    · simp [h,ZMod.card,Site]
    · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar (j+3) h)
  simp only [wave,Fintype.sum_prod_type,← mul_sum,← sum_mul,one]
  simp only [Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
  split_ifs <;> simp [size] <;> tauto

theorem wave_flip (i s : Label k l) : wave i s = wave s i := by
  simp only [wave,mul_comm i.1 s.1, mul_comm i.2 s.2]

theorem atom_zero : atom (0:Label k l) 0 = 1 := by
  funext e
  simp [atom]

theorem atom_mul (i j u v : Label k l) :
    atom i j * atom u v = atom (i+u) (j+v) := by
  funext e
  simp only [Pi.mul_apply,atom,← wave_mul]
  ring

theorem atom_pow (i j : Label k l) (n : ℕ) :
    atom i j ^ n = atom (n • i) (n • j) := by
  induction n with
  | zero => simp [atom_zero]
  | succ n ih => rw [pow_succ,ih,atom_mul,succ_nsmul,succ_nsmul]

theorem atom_sum (i j : Label k l) :
    ∑ e, atom i j e =
      (if i=0 then (size k l : ℂ) else 0) * (if j=0 then (size k l : ℂ) else 0) := by
  rw [Fintype.sum_prod_type]
  simp only [atom,← mul_sum,← sum_mul,wave_sum]

/-- Joint Fourier coefficient of an unnormalized branch kernel. -/
def project (i j : Label k l) : (Entry k l → ℂ) →ₗ[ℂ] ℂ where
  toFun f := (∑ e, atom (-i) j e * f e) / (size k l : ℂ)^2
  map_add' _ _ := by simp only [Pi.add_apply,mul_add,sum_add_distrib,add_div]
  map_smul' t f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      mul_left_comm (atom _ _ _) t,← mul_sum,mul_div_assoc]

theorem project_atom (i j u v : Label k l) :
    project i j (atom u v) = if i = u ∧ j = -v then 1 else 0 := by
  change (∑ e, (atom (-i) j * atom u v) e) / (size k l : ℂ)^2 = _
  rw [atom_mul,atom_sum]
  simp only [add_eq_zero_iff_eq_neg,neg_inj]
  split_ifs <;> simp [← sq,div_self (pow_ne_zero 2 (size_ne k l))] <;> tauto

/-- Unnormalized characters. The normalization is applied once on the
density matrix and once in the change of basis. -/
def chars (k l : ℕ) : Sq (Label k l) := Matrix.of fun s i => wave i s

theorem chars_complete (k l : ℕ) :
    chars k l * (chars k l)ᴴ = (size k l : ℂ) • (1 : Sq (Label k l)) := by
  ext s t
  simp only [chars,Matrix.mul_apply,conjTranspose_apply,of_apply,Complex.star_def]
  have h (i : Label k l) : wave i s * conj (wave i t) = wave (s-t) i := by
    rw [wave_flip i s,wave_flip i t,wave_conj,wave_mul,sub_eq_add_neg]
  simp only [h,wave_sum,sub_eq_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  split <;> simp

def rotate (X : Sq (Label k l)) :=
  (size k l)⁻¹ • ((chars k l)ᴴ * X * chars k l)

theorem rotate_positive {X : Sq (Label k l)} (h : X.PosSemidef) :
    (rotate X).PosSemidef :=
  (h.conjTranspose_mul_mul_same _).smul (inv_nonneg.mpr (size_pos k l).le)

theorem rotate_trace (X : Sq (Label k l)) : (rotate X).trace = X.trace := by
  rw [rotate,Matrix.trace_smul,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    chars_complete,smul_mul_assoc,Matrix.one_mul,Matrix.trace_smul,Complex.real_smul,
    Complex.ofReal_inv,smul_eq_mul,inv_mul_cancel_left₀ (size_ne k l)]

def branchState (f : Entry k l → ℂ) : Sq (Label k l) :=
  Matrix.of fun s t => f (s,t) / (size k l : ℂ)

theorem rotate_entry (f : Entry k l → ℂ) (i j : Label k l) :
    rotate (branchState f) i j = project i j f := by
  rw [rotate,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_inv,Matrix.mul_assoc,
    Matrix.mul_apply]
  change _ = (∑ e, atom (-i) j e * f e) / (size k l : ℂ)^2
  conv_rhs => rw [Fintype.sum_prod_type,sum_div]
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  rw [Matrix.mul_apply,mul_sum,mul_sum,sum_div]
  apply sum_congr rfl
  intro t _
  simp only [chars,conjTranspose_apply,of_apply,Complex.star_def,wave_conj,atom,branchState]
  ring

end Mediation.RingProbe
