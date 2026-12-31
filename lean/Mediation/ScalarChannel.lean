import Mediation.Bipartite
import Mediation.KernelBoundary

/-! Paper I. Finite lists of real branch values, with one observable per
site. The raw exponential uses cross noise g and Hamiltonian phase v.
Partial transpose changes the cross noise sign and moves the phase into
a Hermitian two-by-two form. Both formulas are entrywise identities. -/

noncomputable section
namespace Mediation.Scalar
open scoped Matrix ComplexOrder ComplexConjugate Topology
open Matrix Filter Finset Mediation.Kernel Mediation.Field
set_option maxHeartbeats 4200000

def block (a b g v : ℝ) : Sq (Fin 2) :=
  Matrix.of ![![(a:ℂ),-↑g+↑v*Complex.I], ![-↑g-↑v*Complex.I,(b:ℂ)]]

theorem hermitian (a b g v : ℝ) : (block a b g v).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [block]
  ring

theorem form (a b g v : ℝ) (u : Fin 2 → ℂ) :
    quad (block a b g v) u = Geometry.form a b g (-v) (u 0).re (u 0).im (u 1).re (u 1).im := by
  rw [quad_sum]
  simp [Fin.sum_univ_two,block,Geometry.form,Complex.mul_re,Complex.mul_im]
  ring

theorem scalar_test {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (g v : ℝ) :
    (block a b g v).PosSemidef ↔ g^2 + v^2 ≤ a*b := by
  rw [criterion (hermitian a b g v)]
  have he := Geometry.criterion (g:=g) (v:=-v) ha hb
  rw [neg_sq] at he
  rw [← he]
  constructor
  · intro h x y z w
    have hp := h ![(x:ℂ)+y*Complex.I,(z:ℂ)+w*Complex.I]
    simpa [form] using hp
  · intro h u
    rw [form]
    exact h _ _ _ _

variable {α β : Type*}

def coords (x : α → ℝ) (y : β → ℝ) : Matrix (Fin 2) (α × β) ℂ :=
  Matrix.of ![fun s => (x s.1:ℂ),fun s => (y s.2:ℂ)]

def gram (a b g v : ℝ) (x : α → ℝ) (y : β → ℝ) :=
  (coords x y)ᴴ * block a b g v * coords x y

theorem gram_entry (a b g v : ℝ) (x : α → ℝ) (y : β → ℝ) (s t : α × β) :
    gram a b g v x y s t =
      (a:ℂ)*x s.1*x t.1+(b:ℂ)*y s.2*y t.2-(g:ℂ)*(x s.1*(y t.2:ℂ)+y s.2*(x t.1:ℂ)) +
      (v:ℂ)*Complex.I*(x s.1*(y t.2:ℂ)-y s.2*(x t.1:ℂ)) := by
  simp [gram,coords,block,Matrix.mul_apply,Fin.sum_univ_two]
  ring

def raw (a b g v : ℝ) (x : α → ℝ) (y : β → ℝ) (t : ℝ) : Pair α β :=
  Matrix.of fun s r => Complex.exp ((t:ℂ) *
    (-((a:ℂ)*(↑(x s.1)-↑(x r.1))^2 + (b:ℂ)*(↑(y s.2)-↑(y r.2))^2 +
      2*(g:ℂ)*(↑(x s.1)-↑(x r.1))*(↑(y s.2)-↑(y r.2)))/2
    + Complex.I*(v:ℂ)*((x s.1:ℂ)*y s.2-(x r.1:ℂ)*y r.2)))

def evolve (a b g v : ℝ) (x : α → ℝ) (y : β → ℝ) (t : ℝ) (ρ : Pair α β) :=
  raw a b g v x y t ⊙ ρ

theorem trace_fixed [Fintype α] [Fintype β] (a b g v : ℝ) (x : α → ℝ) (y : β → ℝ)
    (t : ℝ) (ρ : Pair α β) : (evolve a b g v x y t ρ).trace = ρ.trace := by
  simp [trace,evolve,raw]

theorem transpose_identity (a b g v : ℝ) (x : α → ℝ) (y : β → ℝ)
    (t : ℝ) (ρ : Pair α β) :
    transposeB (evolve a b g v x y t ρ) = gaussian (gram a b g v x y) t ⊙ transposeB ρ := by
  ext s r
  simp only [transposeB,evolve,raw,gaussian,centered,of_apply,hadamard_apply,gram_entry]
  congr 2
  ring

variable [Fintype α] [Fintype β]

theorem positive {a b g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : g^2 ≤ a*b) (v : ℝ)
    (x : α → ℝ) (y : β → ℝ) {t : ℝ} (ht : 0 ≤ t) {ρ : Pair α β} (hr : ρ.PosSemidef) :
    (evolve a b g v x y t ρ).PosSemidef := by
  let f (s : α × β) := Complex.exp ((t:ℂ)*Complex.I*v*x s.1*y s.2)
  have he : raw a b g v x y t = gaussian (gram a b (-g) 0 x y) t ⊙ vecMulVec f (star f) := by
    ext s r
    simp only [raw,gaussian,centered,of_apply,hadamard_apply,gram_entry,vecMulVec,f,
      Pi.star_apply,Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
      Complex.ofReal_neg,Complex.ofReal_zero,← Complex.exp_add]
    congr 1
    ring
  have hc : (block a b (-g) 0).PosSemidef := (scalar_test ha hb _ _).mpr (by simpa using hg)
  rw [evolve,he]
  exact ((gaussian_positive (hc.conjTranspose_mul_mul_same _) ht).hadamard
    (posSemidef_vecMulVec_self_star f)).hadamard hr

theorem preserves_ppt {a b g v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : g^2+v^2 ≤ a*b)
    (x : α → ℝ) (y : β → ℝ) {t : ℝ} (ht : 0 ≤ t) {ρ : Pair α β}
    (hr : (transposeB ρ).PosSemidef) : (transposeB (evolve a b g v x y t ρ)).PosSemidef := by
  rw [transpose_identity]
  exact (gaussian_positive (((scalar_test ha hb _ _).mpr hs).conjTranspose_mul_mul_same _) ht).hadamard hr

end Mediation.Scalar
