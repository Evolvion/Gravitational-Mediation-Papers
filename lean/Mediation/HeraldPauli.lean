import Mediation.HeraldFilter

/-! The exact four real Pauli coordinates of a one-qubit Hermitian
matrix. Congruence by an arbitrary complex filter acts linearly and
composition of filters is multiplication of their real matrices. -/

noncomputable section
namespace Mediation.Herald
open Matrix
set_option maxHeartbeats 2600000

abbrev Quad := Fin 4 → ℝ
abbrev RealMap := Matrix (Fin 4) (Fin 4) ℝ

def encode (z : Quad) : Local :=
  !![z 0+z 3,z 1-Complex.I*z 2; z 1+Complex.I*z 2,z 0-z 3]
def unpack (A : Local) : Quad :=
  ![((A 0 0).re+(A 1 1).re)/2,(A 1 0).re,(A 1 0).im,((A 0 0).re-(A 1 1).re)/2]

theorem unpack_encode (z : Quad) : unpack (encode z) = z := by
  funext i
  fin_cases i <;> simp [encode,unpack]

theorem encode_injective : Function.Injective encode :=
  Function.LeftInverse.injective unpack_encode

theorem encode_hermitian (z : Quad) : (encode z)ᴴ = encode z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [encode]
  ring

theorem encode_unpack {A : Local} (h : A.IsHermitian) : encode (unpack A) = A := by
  have a := congrArg Complex.im (h.apply 0 0)
  have b := congrArg Complex.im (h.apply 1 1)
  have c := congrArg Complex.re (h.apply 0 1)
  have d := congrArg Complex.im (h.apply 0 1)
  simp at a b c d
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [encode,unpack] <;> linarith only [a,b,c,d]

theorem encode_add (x y : Quad) : encode (x+y) = encode x+encode y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [encode] <;> ring

theorem encode_smul (r : ℝ) (x : Quad) : encode (r • x) = r • encode x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [encode,Complex.real_smul] <;> ring

theorem image_encode (F : Local) (z : Quad) :
    encode (unpack (F * encode z * Fᴴ)) = F * encode z * Fᴴ := by
  apply encode_unpack
  rw [Matrix.IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    encode_hermitian,mul_assoc]

def represent (F : Local) : Quad →ₗ[ℝ] Quad where
  toFun z := unpack (F * encode z * Fᴴ)
  map_add' x y := by
    apply encode_injective
    rw [image_encode,encode_add,encode_add,image_encode,image_encode,mul_add,add_mul]
  map_smul' r x := by
    apply encode_injective
    rw [image_encode,encode_smul, RingHom.id_apply,encode_smul,image_encode,
      Matrix.mul_smul,Matrix.smul_mul]

def transfer (F : Local) : RealMap := Matrix.toLin'.symm (represent F)

theorem transfer_eq (F : Local) (z : Quad) :
    encode (transfer F *ᵥ z) = F * encode z * Fᴴ := by
  rw [← Matrix.toLin'_apply,transfer,LinearEquiv.apply_symm_apply]
  exact image_encode _ _

theorem transfer_one : transfer 1 = 1 := by
  apply Matrix.mulVec_injective
  funext z
  apply encode_injective
  rw [transfer_eq,Matrix.one_mulVec,conjTranspose_one,one_mul,mul_one]

theorem transfer_mul (F G : Local) : transfer (F*G) = transfer F*transfer G := by
  apply Matrix.mulVec_injective
  funext z
  apply encode_injective
  rw [← Matrix.mulVec_mulVec,transfer_eq,transfer_eq,transfer_eq,conjTranspose_mul]
  simp only [mul_assoc]

theorem transfer_smul (r : ℝ) (F : Local) : transfer (r • F) = r^2 • transfer F := by
  apply Matrix.mulVec_injective
  funext z
  apply encode_injective
  rw [Matrix.smul_mulVec,encode_smul,transfer_eq,transfer_eq,conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,sq]

end Mediation.Herald
