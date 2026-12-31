import Mediation.ArcCharge

/-! A negative resolvent bound removes the single negative square.
For two constrained probes the negative block is simply zero. -/

noncomputable section
namespace Mediation.ArcPoly
open scoped InnerProductSpace lp
open Filter Topology Mediation.Harmonic

variable {g : Mesh} {T U : Finset ℕ} {X Y Z W : Pattern}

theorem lead_ne (h : Valid g) (hZ : graded U Z) (hW : graded U W)
    (ez : evenSlots U Z) (ew : evenSlots U W)
    (hp : price h false U Z + price h true U W < 0) : lead h U Z ≠ 0 := by
  intro hl
  have hh : graded ∅ 0 := by simp [graded]
  have h0 : lead h ∅ 0 = 0 := by simp [lead,row]
  have h1 := total_square h false hh hZ ez 1 (by simp [h0,hl])
  have h2 := total_square h true hh hW ew 1 (by simp)
  simp only [interaction,amplitude,pair,Finset.empty_inter,Finset.sum_empty,mul_zero,
    sub_zero,zero_add,one_pow,one_mul] at h1 h2
  exact hp.not_ge (add_nonneg h1 h2)

theorem graded.add (hx : graded T X) (hy : graded T Y) : graded T (X+Y) := by
  intro i hi n hn
  simp [hx i hi n hn,hy i hi n hn]

theorem graded.sub (hx : graded T X) (hy : graded T Y) : graded T (X-Y) := by
  intro i hi n hn
  simp [hx i hi n hn,hy i hi n hn]

theorem amplitude_sum (T : Finset ℕ) (X Y : Pattern) :
    amplitude T (X+Y) + amplitude T (X-Y) = 2*(amplitude T X + amplitude T Y) := by
  simp only [amplitude,← Finset.sum_add_distrib,Finset.mul_sum,Pi.add_apply,Pi.sub_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_add_sq_real,norm_sub_sq_real]
  ring

theorem interaction_diff (s : ℝ) (T : Finset ℕ) (X Y : Pattern) :
    interaction s T (X+Y) (X+Y) - interaction s T (X-Y) (X-Y) =
      4*interaction s T X Y := by
  rw [interaction_add,interaction_sub,interaction_comm _ _ (X+Y) X,
    interaction_comm _ _ (X+Y) Y,interaction_comm _ _ (X-Y) X,interaction_comm _ _ (X-Y) Y,
    interaction_add,interaction_add,interaction_sub,interaction_sub,interaction_comm _ _ Y X]
  ring

theorem score_test (h : Valid g) (hx : graded T X) (hy : graded T Y)
    (ax : amplitude T X ≤ 1) (ay : amplitude T Y ≤ 1)
    (hZ : graded U Z) (hW : graded U W) (ez : evenSlots U Z) (ew : evenSlots U W)
    (hp : price h false U Z + price h true U W < 0)
    (ho : pair T U (X+Y) Z + pair T U (X-Y) W = 0) :
    interaction (distance g) T X Y ≤ lambda := by
  let c := -(rate g false 0 * lead h T (X+Y)) / lead h U Z
  have hc : rate g false 0 * lead h T (X+Y) + c * lead h U Z = 0 := by
    unfold c
    rw [div_mul_cancel₀ _ (lead_ne h hZ hW ez ew hp),add_neg_cancel]
  have h1 := total_square h false (hx.add hy) hZ ez c (fun _ => hc)
  have h2 := total_square h true (hx.sub hy) hW ew c (by simp)
  have h3 := add_nonneg h1 h2
  norm_num only [sign,Bool.false_eq_true,ite_true,ite_false,Int.cast_one,Int.cast_neg] at h3
  have ha : amplitude T (X+Y) + amplitude T (X-Y) ≤ 4 := by
    rw [amplitude_sum]
    linarith
  linarith only [h3,mul_le_mul_of_nonneg_left ha lambda_pos.le,
    mul_eq_zero_of_right (2*c) ho,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hp.le,
    interaction_diff (distance g) T X Y]

end Mediation.ArcPoly
