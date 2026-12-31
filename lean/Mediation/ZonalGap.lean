import Mediation.Zonal

/-! A uniform two-degree bound from the Legendre recurrence. No
compactness assumption on a chosen set of axes is required. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

structure Zonal where
  z : ℕ → Modes
  cosine : ℝ
  inRange : |cosine| ≤ 1
  unit : ∀ l, ‖z l‖ = 1
  base : z 0 0 = 1
  recurrence : ∀ n : ℕ, (n + 2 : ℝ) * z (n+2) 0 =
    (2*n+3 : ℝ) * cosine * z (n+1) 0 - (n+1 : ℝ) * z n 0

def epsilon (p : ℕ) : ℝ := (1/5)^p

theorem epsilon_pos (p : ℕ) : 0 < epsilon p := by unfold epsilon; positivity

theorem backwards (Z : Zonal) (p : ℕ) :
    |Z.z p 0| ≤ 3 * |Z.z (p+1) 0| + 2 * |Z.z (p+2) 0| := by
  have hp := Nat.cast_nonneg (α := ℝ) p
  have he : ((p:ℝ)+1) * Z.z p 0 =
      (2*p+3 : ℝ) * Z.cosine * Z.z (p+1) 0 - (p + 2 : ℝ) * Z.z (p+2) 0 := by
    linarith only [Z.recurrence p]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (p:ℝ)+1)
  have h := abs_sub ( (2*p+3 : ℝ) * Z.cosine * Z.z (p+1) 0) ((p + 2 : ℝ) * Z.z (p+2) 0)
  rw [← he, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (p:ℝ)+1),
    abs_of_pos (by positivity : 0 < 2*(p:ℝ)+3), abs_of_pos (by positivity : 0 < (p:ℝ)+2)] at h
  have hc := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity : 0 ≤ 2*(p:ℝ)+3) Z.inRange)
    (abs_nonneg (Z.z (p+1) 0))
  linarith only [h,hc,mul_nonneg hp (abs_nonneg (Z.z (p+1) 0)),
    mul_nonneg hp (abs_nonneg (Z.z (p+2) 0))]

theorem separated (Z : Zonal) (p : ℕ) :
    epsilon p ≤ |Z.z p 0| ∨ epsilon p ≤ |Z.z (p+1) 0| := by
  induction p with
  | zero => left; rw [Z.base]; norm_num [epsilon]
  | succ p ih =>
    have he : epsilon (p+1) = epsilon p / 5 := by rw [epsilon, epsilon, pow_succ]; ring
    by_contra! h
    rcases ih with hl | hr
    · linarith only [backwards Z p,hl,he,h.1,h.2]
    · linarith only [hr,he,h.1,epsilon_pos p]

def pinch (p i n : ℕ) : ℝ := if n = i then penalty i (epsilon p) else 1

theorem pinch_unit (p i : ℕ) : Contracts (pinch p i) := by
  intro n
  unfold pinch
  split
  · rw [abs_of_nonneg (show 0 ≤ penalty i (epsilon p) from Real.sqrt_nonneg _)]
    exact (penalty_lt i (epsilon_pos p)).le
  · simp

theorem pinch_strict (p i : ℕ) : |pinch p i i| < 1 := by
  rw [pinch, ite_eq_left rfl, abs_of_nonneg (show 0 ≤ penalty i (epsilon p) from Real.sqrt_nonneg _)]
  exact penalty_lt _ (epsilon_pos _)

theorem one_degree (Z : Zonal) (p : ℕ) :
    ∃ i, (i = p ∨ i = p+1) ∧ ∀ l (x : Modes), ⟪Z.z l,x⟫_ℝ = 0 →
      ‖angular l x‖ ≤ pinch p i l * ‖x‖ := by
  have hh : ∃ i, (i = p ∨ i = p+1) ∧ epsilon p ≤ |Z.z i 0| := by
    rcases separated Z p with h|h
    · exact ⟨p,Or.inl rfl,h⟩
    · exact ⟨p+1,Or.inr rfl,h⟩
  obtain ⟨i,hi,he⟩ := hh
  refine ⟨i,hi,?_⟩
  intro l x hx
  by_cases h : l = i
  · subst l
    rw [pinch, ite_eq_left rfl]
    exact weighted_loss i (epsilon_pos _) (Z.unit _) hx he
  · rw [pinch, ite_eq_right h, one_mul]
    exact angular_norm _ _

end Mediation.Harmonic
