import Mediation.HeraldBell

/-! Identification of the endpoint spectra. The computational order is
00,01,10,11. Columns of the unnormalized Bell matrix have norm √2. -/

noncomputable section
namespace Mediation.Herald
open Matrix
set_option maxHeartbeats 5500000
set_option maxRecDepth 3500

def computational (p : Plane) : PairMatrix :=
  let a : ℂ := (1+p.2)/4
  let b : ℂ := (1-p.2)/4
  let c : ℂ := p.1/2
  !![a,0,0,0; 0,b,c,0; 0,c,b,0; 0,0,0,a]

def bellMatrix : PairMatrix :=
  !![1,1,0,0; 0,0,1,1; 0,0,1,-1; 1,-1,0,0]

def spinFlip : PairMatrix :=
  !![0,0,0,-1; 0,0,1,0; 0,1,0,0; -1,0,0,0]

def bobIndex (i j : Fin 4) : Fin 4 := 2*(i/2)+(j%2)

def partialTranspose (A : PairMatrix) : PairMatrix :=
  Matrix.of (fun i j => A (bobIndex i j) (bobIndex j i))

theorem bell_norm : bellMatrixᴴ * bellMatrix = (2:ℂ) • (1 : PairMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bellMatrix,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]

theorem flip_invariant (p : Plane) :
    spinFlip * (computational p).map star * spinFlip = computational p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_four] <;>
    simp [spinFlip,computational,map_ofNat]

theorem bell_spectrum (p : Plane) :
    computational p * bellMatrix = bellMatrix * bell p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bellMatrix,bell,computational,populations,Matrix.mul_apply,Fin.sum_univ_four,
      Matrix.diagonal_apply] <;> ring

theorem transpose_spectrum (p : Plane) :
    partialTranspose (computational p) * bellMatrix =
      bellMatrix * Matrix.diagonal (fun i : Fin 4 => ((1/2-populations p (3-i):ℝ):ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [partialTranspose,bobIndex,bellMatrix,computational,populations,Matrix.mul_apply,
      Fin.sum_univ_four,Matrix.diagonal_apply] <;> ring

theorem negative_parts (p : Plane) :
    ∑ i : Fin 4, max 0 (-(1/2-populations p (3-i))) = negativity p := by
  simp only [neg_sub,negativity]
  rw [← Equiv.sum_comp (Equiv.subLeft (3:Fin 4))
    (fun i => max 0 (populations p i - 1/2))]
  rfl

end Mediation.Herald
