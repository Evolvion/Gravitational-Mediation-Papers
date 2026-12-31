import Mediation.SpinFilter

/-! Paper II, invariant spin cone. The four Pauli components have indices
0,1,2,3. We compute the diagonal of the frozen-frame differential equation
by contraction. The frame itself and its differentiability are external. -/

noncomputable section
namespace Mediation.Spin
open Mediation.Controls
set_option maxHeartbeats 3200000

def K (x u : Axis) : Fin 4 → Fin 4 → ℝ :=
  ![![0, u 0, u 1, u 2], ![u 0, 0, -x 2, x 1],
    ![u 1, x 2, 0, -x 0], ![u 2, -x 1, x 0, 0]]

def L (x u : Axis) := K (-u) x

def frame (t : Axis) : Fin 4 → ℝ := ![1, t 0, t 1, t 2]

/-- Diagonal of ½(K_A²R + R(K_B²)ᵀ) + h K_A R K_Bᵀ
+ (w/2)(K_A R L_Bᵀ + L_A R K_Bᵀ), for diagonal R. -/
def rate (t x u y v : Axis) (h w : ℝ) (i : Fin 4) :=
  ∑ j, ((K x u i j * K x u j i + K y v i j * K y v j i) * frame t i / 2 +
    h * K x u i j * frame t j * K y v i j +
    w / 2 * (K x u i j * frame t j * L y v i j + L x u i j * frame t j * K y v i j))

def flux (t x u y v : Axis) (h w : ℝ) :=
  (∑ i : Fin 3, t i * rate t x u y v h w i.succ) - rate t x u y v h w 0

def cost (t x u y v : Axis) (h w : ℝ) :=
  row (t 1) (t 2) (t 1*t 2) h w (x 0) (u 0) (y 0) (v 0) +
  row (t 2) (t 0) (t 2*t 0) h w (x 1) (u 1) (y 1) (v 1) +
  row (t 0) (t 1) (t 0*t 1) h w (x 2) (u 2) (y 2) (v 2)

theorem contraction (t x u y v : Axis) (h w : ℝ) :
    2 * flux t x u y v h w = (len t-1)*(len u+len v) - cost t x u y v h w := by
  simp [flux, rate, frame, K, L, len, cost, row, Fin.sum_univ_succ]
  ring

/-- A slope bound follows from the actual two rates, including a zero product. -/
theorem scaled_rate {a b c : ℝ} (hc : c^2 ≤ a*b) : |c / Real.sqrt (a*b)| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases ((sq_nonneg c).trans hc).eq_or_lt with he|hp
  · rw [← he, Real.sqrt_zero, div_zero]
    norm_num
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hp), one_mul]
  exact Real.le_sqrt_of_sq_le (by rwa [sq_abs])

def mid (a b c : ℝ) := max (min a b) (max (min b c) (min c a))

theorem common_interval (a b c : ℝ) :
    min a b ≤ mid a b c ∧ mid a b c ≤ max a b ∧
    min b c ≤ mid a b c ∧ mid a b c ≤ max b c ∧
    min c a ≤ mid a b c ∧ mid a b c ≤ max c a := by
  unfold mid
  simp only [max_le_iff, le_max_iff, min_le_iff]
  grind

/-- Use the same multiplier in all three coordinate inequalities. -/
theorem signed_row {a b m h w : ℝ} (lo : min (a^2) (b^2) ≤ m)
    (hi : m ≤ max (a^2) (b^2)) (hh : |h| ≤ 1) (hw : |w| ≤ 1) (x u y v : ℝ) :
    0 ≤ row a b (a*b) h w x u y v - 2*m*w*h*(x*u + y*v) := by
  rcases le_total |b| |a| with hba|hab
  · have hs : b^2 ≤ a^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) hba 2
    rw [min_eq_right hs] at lo
    rw [max_eq_left hs] at hi
    have e := axis (m:=m) (abs_nonneg b) hba
      (by rwa [sq_abs]) (by rwa [sq_abs]) (abs_mul a b) hh hw x u y v
    simpa only [row,sq_abs] using e
  · have hs : a^2 ≤ b^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) hab 2
    rw [min_eq_left hs] at lo
    rw [max_eq_right hs] at hi
    have e := axis (m:=m) (c:=a*b) (abs_nonneg a) hab
      (by rwa [sq_abs]) (by rwa [sq_abs]) (by rw [abs_mul, mul_comm]) hh hw x u y v
    simp only [row,sq_abs] at e ⊢
    linarith only [e]

def ortho (x u : Axis) : Prop := ∑ i, x i * u i = 0

theorem cost_nonneg (t : Axis) {x u y v : Axis} {h w : ℝ}
    (hx : ortho x u) (hy : ortho y v) (hh : |h| ≤ 1) (hw : |w| ≤ 1) :
    0 ≤ cost t x u y v h w := by
  obtain ⟨l2,r2,l0,r0,l1,r1⟩ := common_interval (t 0 ^ 2) (t 1 ^ 2) (t 2 ^ 2)
  have e0 := signed_row l0 r0 hh hw (x 0) (u 0) (y 0) (v 0)
  have e1 := signed_row l1 r1 hh hw (x 1) (u 1) (y 1) (v 1)
  have e2 := signed_row l2 r2 hh hw (x 2) (u 2) (y 2) (v 2)
  unfold cost
  simp only [ortho, Fin.sum_univ_three] at hx hy
  let m := mid (t 0 ^ 2) (t 1 ^ 2) (t 2 ^ 2)
  have ex := congrArg (fun z : ℝ => 2*m*w*h*z) hx
  have ey := congrArg (fun z : ℝ => 2*m*w*h*z) hy
  dsimp only [m] at ex ey
  linarith only [e0, e1, e2, ex, ey]

theorem flux_bound (t : Axis) {x u y v : Axis} {h w : ℝ}
    (hx : ortho x u) (hy : ortho y v) (hh : |h| ≤ 1) (hw : |w| ≤ 1) :
    2 * flux t x u y v h w ≤ (len t-1)*(len u+len v) := by
  rw [contraction]
  exact sub_le_self _ (cost_nonneg t hx hy hh hw)

end Mediation.Spin
