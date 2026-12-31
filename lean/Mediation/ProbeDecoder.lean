import Mediation.GaussianState

/-! Local Fourier basis change followed by the two Kraus branches on each
side. The unused Fourier mode resets to zero in its own branch. The
decoder sums all four outcomes and preserves the trace of every input. -/

noncomputable section
namespace Mediation.Probe
open scoped ComplexConjugate ComplexOrder Matrix
open Matrix Finset
open Mediation.Field
set_option maxHeartbeats 4200000

def fourier : Sq Label := Matrix.of fun s i => wave i s / 3

theorem flip_wave (i s : Label) : wave i s = wave s i := by
  simp only [wave,mul_comm i.1 s.1, mul_comm i.2 s.2]

theorem complete : fourier * fourierᴴ = 1 := by
  ext s t
  simp only [fourier,Matrix.mul_apply,conjTranspose_apply,of_apply,Complex.star_def,
    map_div₀,map_ofNat,wave_conj]
  have h (i : Label) : wave i s / 3 * (wave (-i) t / 3) = wave (s-t) i / 9 := by
    rw [flip_wave i s,← wave_conj,flip_wave i t,wave_conj,sub_eq_add_neg, ← wave_mul]
    ring
  simp only [h,← sum_div,wave_sum,sub_eq_zero,Matrix.one_apply]
  split <;> norm_num

def rotate (X : Sq Label) := fourierᴴ * X * fourier

theorem rotate_positive {X : Sq Label} (h : X.PosSemidef) : (rotate X).PosSemidef :=
  h.conjTranspose_mul_mul_same _

theorem rotate_trace (X : Sq Label) : (rotate X).trace = X.trace := by
  rw [rotate,trace_mul_comm,← Matrix.mul_assoc,complete,Matrix.one_mul]

theorem rotate_entry (X : Sq Label) (i j : Label) :
    rotate X i j = (∑ e : Entry, atom (-i) j e * X e.1 e.2)/9 := by
  rw [rotate,Matrix.mul_assoc,Matrix.mul_apply]
  conv_rhs => rw [Fintype.sum_prod_type,sum_div]
  apply sum_congr rfl
  intro s _
  rw [Matrix.mul_apply,mul_sum,sum_div]
  apply sum_congr rfl
  intro t _
  simp only [fourier,conjTranspose_apply,of_apply,Complex.star_def,map_div₀,
    map_ofNat,wave_conj,atom]
  ring

def source (r : Bool) (i : Bit) : Site := if r then 2 else if i = 0 then 0 else 1
def mask (r : Bool) (i : Bit) : ℂ := if r && i != 0 then 0 else 1

def address (r s : Bool) (i : Bit × Bit) : Label := (source r i.1,source s i.2)
def flag (r s : Bool) (i : Bit × Bit) := mask r i.1 * mask s i.2

def branch (X : Sq Label) (r s : Bool) : Pair Bit Bit :=
  Matrix.diagonal (flag r s) * X.submatrix (address r s) (address r s) *
    (Matrix.diagonal (flag r s))ᴴ

def decode (X : Sq Label) := branch X false false + branch X false true +
  branch X true false + branch X true true

theorem decode_positive {X : Sq Label} (h : X.PosSemidef) : (decode X).PosSemidef := by
  have hb (r s : Bool) : (branch X r s).PosSemidef :=
    (h.submatrix _).mul_mul_conjTranspose_same _
  exact (((hb _ _).add (hb _ _)).add (hb _ _)).add (hb _ _)

theorem branch_entry (X : Sq Label) (r s : Bool) (i j : Bit × Bit) :
    branch X r s i j = flag r s i * X (address r s i) (address r s j) * conj (flag r s j) := by
  rw [branch,Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp

theorem sum_site (f : Site → ℂ) : ∑ i, f i = f 0 + f 1 + f 2 := by
  have h : (univ : Finset Site) = {0,1,2} := by decide
  rw [h]
  simp (config := {decide := true}) [add_assoc]

theorem decode_trace (X : Sq Label) : (decode X).trace = X.trace := by
  simp [trace,Fintype.sum_prod_type,Bit,Fin.sum_univ_two,sum_site,decode,
    branch_entry,flag,mask,address,source]
  ring

def output (M : Moments) (x : ℝ) := decode (rotate (state M x))

theorem output_state {M : Moments} (h : (covariance M).PosSemidef) {x : ℝ} (hx : 0 ≤ x) :
    (output M x).PosSemidef ∧ (output M x).trace = 1 :=
  ⟨decode_positive (rotate_positive (state_positive h hx)),
    by rw [output,decode_trace,rotate_trace,normalized]⟩

end Mediation.Probe
