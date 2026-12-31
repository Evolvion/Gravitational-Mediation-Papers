import Mediation.Controls
import Mathlib.Data.Fin.VecNotation

/-! Paper II, Lemma on stability under product filtering. Work directly
with real spin arrays in the two effect frames. The input has zero single-site
means. No singular-value optimization is needed for the CHSH estimate. -/

noncomputable section
namespace Mediation.Spin
set_option maxHeartbeats 2600000

abbrev Axis := Fin 3 → ℝ
abbrev Tensor := Fin 3 → Axis

def len (a : Axis) := ∑ i, a i ^ 2
def mass (T : Tensor) := ∑ i, ∑ j, T i j ^ 2

def coefficients (a a' b b' : Axis) : Tensor := fun i j =>
  a i * (b j + b' j) + a' i * (b j - b' j)

def score (T : Tensor) (a a' b b' : Axis) :=
  ∑ i, ∑ j, T i j * coefficients a a' b b' i j

theorem coefficient_mass {a a' b b' : Axis} (ha : len a = 1) (ha' : len a' = 1)
    (hb : len b = 1) (hb' : len b' = 1) :
    mass (coefficients a a' b b') = 4 := by
  have identity : mass (coefficients a a' b b') =
      (len a + len a') * (len b + len b') +
      2 * (len a - len a') * (∑ j, b j * b' j) +
      2 * (∑ i, a i * a' i) * (len b - len b') := by
    simp only [mass, len, coefficients, Fin.sum_univ_three]
    ring
  rw [identity, ha, ha', hb, hb']
  ring

theorem chsh {T : Tensor} (ht : mass T ≤ 1) {a a' b b' : Axis}
    (ha : len a = 1) (ha' : len a' = 1) (hb : len b = 1) (hb' : len b' = 1) :
    |score T a a' b b'| ≤ 2 := by
  let W := coefficients a a' b b'
  have hw : mass W = 4 := coefficient_mass ha ha' hb hb'
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun p => T p.1 p.2) (fun p => W p.1 p.2)
  simp only [Fintype.sum_prod_type] at h
  change score T a a' b b' ^ 2 ≤ mass T * mass W at h
  rw [hw] at h
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  linarith only [ht,h]

def keep (f : ℝ) (i : Fin 3) : ℝ := if i = 2 then 1 else Real.sqrt (1-f^2)

def filtered (T : Tensor) (f h : ℝ) : Tensor := fun i j =>
  (keep f i * keep h j * T i j + if i = 2 ∧ j = 2 then f*h else 0) /
    (1+f*h*T 2 2)

def cornerMass (T : Tensor) := T 0 0 ^ 2 + T 0 1 ^ 2 + T 1 0 ^ 2 + T 1 1 ^ 2
def columnMass (T : Tensor) := T 0 2 ^ 2 + T 1 2 ^ 2
def rowMass (T : Tensor) := T 2 0 ^ 2 + T 2 1 ^ 2

theorem split (T : Tensor) :
    mass T = cornerMass T + columnMass T + rowMass T + T 2 2 ^ 2 := by
  simp only [mass, cornerMass, columnMass, rowMass, Fin.sum_univ_three]
  ring

theorem output (T : Tensor) (f h : ℝ) (hf : f^2 ≤ 1) (hh : h^2 ≤ 1) :
    mass (filtered T f h) =
    ((1-f^2)*(1-h^2)*cornerMass T + (1-f^2)*columnMass T +
      (1-h^2)*rowMass T + (T 2 2+f*h)^2)/(1+f*h*T 2 2)^2 := by
  simp [split, cornerMass, rowMass, columnMass, filtered, keep, div_pow, mul_pow,
    Real.sq_sqrt (sub_nonneg.mpr hf), Real.sq_sqrt (sub_nonneg.mpr hh)]
  ring

/-- Valid up to and including rank-one effects, for positive branch trace. -/
theorem stability {T : Tensor} (ht : mass T ≤ 1) {f h : ℝ} (hf : f^2 ≤ 1) (hh : h^2 ≤ 1)
    (live : 0 < 1+f*h*T 2 2) : mass (filtered T f h) ≤ 1 := by
  have hC : 0 ≤ cornerMass T := by unfold cornerMass; positivity
  have hU : 0 ≤ columnMass T := by unfold columnMass; positivity
  have hV : 0 ≤ rowMass T := by unfold rowMass; positivity
  have nf := sub_nonneg.mpr hf
  have nh := sub_nonneg.mpr hh
  have nfh : 0 ≤ 1-f^2*h^2 := by
    nlinarith only [hf,mul_nonneg (sq_nonneg f) nh]
  rw [output T f h hf hh, div_le_iff₀ (sq_pos_of_pos live), one_mul]
  rw [split] at ht
  linarith only [mul_nonneg nfh (sub_nonneg.mpr ht),
    mul_nonneg (mul_nonneg (sq_nonneg f) nh) hC,
    mul_nonneg (mul_nonneg (sq_nonneg h) nf) hC,
    mul_nonneg (mul_nonneg (sq_nonneg f) nh) hU,
    mul_nonneg (mul_nonneg (sq_nonneg h) nf) hV]

theorem filtered_chsh {T : Tensor} (ht : mass T ≤ 1) {f h : ℝ}
    (hf : f^2 ≤ 1) (hh : h^2 ≤ 1) (live : 0 < 1+f*h*T 2 2)
    {a a' b b' : Axis} (ha : len a = 1) (ha' : len a' = 1)
    (hb : len b = 1) (hb' : len b' = 1) :
    |score (filtered T f h) a a' b b'| ≤ 2 :=
  chsh (stability ht hf hh live) ha ha' hb hb'

/-- Conditioning on any family of accepted histories is safe if the
weights do not depend on the settings. Zero-weight branches are allowed. -/
theorem mixture {ι : Type*} (F : Finset ι) (p s : ι → ℝ)
    (hp : ∀ i ∈ F, 0 ≤ p i) (live : 0 < ∑ i ∈ F, p i)
    (hs : ∀ i ∈ F, 0 < p i → |s i| ≤ 2) :
    |(∑ i ∈ F, p i * s i) / ∑ i ∈ F, p i| ≤ 2 := by
  rw [abs_div, abs_of_pos live, div_le_iff₀ live, mul_comm, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ F).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul, abs_of_nonneg (hp i hi)]
  rcases (hp i hi).eq_or_lt with h|h
  · rw [← h, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (hs i hi h) h.le

end Mediation.Spin
