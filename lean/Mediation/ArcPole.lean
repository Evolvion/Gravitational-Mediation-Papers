import Mediation.ArcBound

/-! At the pole the axial coordinate vanishes identically.
Projection of the free partner therefore preserves the interaction. -/

noncomputable section
namespace Mediation.ArcPoly
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

variable {p : ℕ} {T : Finset ℕ} {X Y : Pattern} {g : Mesh}

theorem transverse_adm (hx : admissible p T X) : admissible p T (transverse X) := by
  refine ⟨fun i hi hl => by simp [transverse,longitudinal,hx.1 i hi hl],?_,?_⟩
  · intro l hl n hn
    have he : n ≠ 0 := by unfold order at hn; omega
    change (X l - X l 0 • e 0 : Modes) n = 0
    rw [← coordinate,inner_sub_right,coordinate,hx.2.1 _ hl _ hn,real_inner_smul_right,
      coordinate]
    simp [e,lp.single_apply,he]
  apply le_trans _ hx.2.2
  exact Finset.sum_le_sum fun i _ => (transverse_size X i).le.trans (sub_le_self _ (sq_nonneg _))

theorem pole_diag (h : Valid g) (hx : admissible p T X) (hz : ∀ l ∈ T, X l 0 = 0) :
    interaction (distance g) T X X ≤ lambda := by
  have he : lead h T X = 0 := by
    have hr : row T X 0 = 0 := Finset.sum_eq_zero fun l hl => by rw [hz l hl,zero_smul]
    simp [lead,hr]
  have hs := total_square h false hx.2.1 (show graded ∅ 0 by simp [graded])
    (by simp [evenSlots]) 0 (by simp [he])
  norm_num [sign] at hs
  exact le_trans hs (mul_le_of_le_one_right lambda_pos.le hx.2.2)

theorem pole_score (h : Valid g) (hx : admissible p T X) (hy : admissible p T Y)
    (hz : orthogonal T X (axisOf pole)) :
    interaction (distance g) T X Y ≤ lambda := by
  have hx0 (l : ℕ) (hl : l ∈ T) : X l 0 = 0 := by
    have ha := hz l hl
    change ⟪zonalVector l pole.val,X l⟫_ℝ = 0 at ha
    rwa [pole_vector,coordinate] at ha
  have hs : interaction (distance g) T X (longitudinal Y) = 0 := by
    unfold longitudinal
    rw [scalar_row]
    exact Finset.sum_eq_zero fun i hi => by simp [hx0 i hi]
  have hh := interaction_mean (dist_gt h) T X (transverse Y)
  have he := pole_diag h (transverse_adm hy) (fun l _ => transverse_zero Y l)
  have hv : interaction (distance g) T X (transverse Y) = interaction (distance g) T X Y :=
    by rw [transverse,interaction_sub,hs,sub_zero]
  rw [hv] at hh
  exact (le_abs_self _).trans (hh.trans (by linarith only [he,pole_diag h hx hx0]))

end Mediation.ArcPoly
