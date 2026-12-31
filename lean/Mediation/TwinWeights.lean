import Mediation.TwinExtension

/-! Sum over the discarded label, including all its spectator
multiplicities. Displacing the integral separately for each summand
gives the exact common Gaussian law, with no truncation. -/

noncomputable section
namespace Mediation.Twin
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000

variable {α : Type} [Fintype α]

def weight (b : α → Bool) (U : Sq α) (i : Bool) :=
  ∑ j, if b j = i then (U j j).re else 0

omit [Fintype α] in
theorem diag_real {U : Sq α} (hu : U.PosSemidef) (j : α) : ((U j j).re:ℂ) = U j j := by
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp hu.diag_nonneg).2

omit [Fintype α] in
theorem diag_nn {U : Sq α} (hu : U.PosSemidef) (j : α) : 0 ≤ (U j j).re :=
  (Complex.nonneg_iff.mp hu.diag_nonneg).1

theorem weight_nn (b : α → Bool) {U : Sq α} (hu : U.PosSemidef) (i : Bool) :
    0 ≤ weight b U i :=
  Finset.sum_nonneg fun j _ => ite_nonneg (diag_nn hu j) le_rfl

theorem weight_entry (b : α → Bool) {U : Sq α} (hu : U.PosSemidef) (j : α) :
    ‖U j j‖ ≤ weight b U (b j) := by
  rw [← diag_real hu j,Complex.norm_of_nonneg (diag_nn hu j)]
  calc
    _ = (if b j = b j then (U j j).re else 0) := (ite_eq_left rfl).symm
    _ ≤ _ := Finset.single_le_sum (f:=fun i => if b i=b j then (U i i).re else 0)
      (fun i _ => ite_nonneg (diag_nn hu _) le_rfl) (Finset.mem_univ _)

theorem weight_total (b : α → Bool) (U : Sq α) :
    weight b U false + weight b U true = U.trace.re := by
  simp only [weight,← Finset.sum_add_distrib,trace,diag_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases b i <;> simp

theorem weight_pos (b : α → Bool) {U : Sq α} (hu : U.PosSemidef) (h : U ≠ 0) :
    0 < weight b U false + weight b U true := by
  rw [weight_total]
  obtain ⟨hl,hi⟩ := Complex.nonneg_iff.mp hu.trace_nonneg
  exact hl.lt_of_ne (fun he => h (hu.trace_eq_zero_iff.mp (Complex.ext he.symm hi.symm)))

theorem weight_sum (b : α → Bool) {U : Sq α} (hu : U.PosSemidef) (q : Bool → ℂ) :
    ∑ j, U j j * q (b j) = weight b U false * q false + weight b U true * q true := by
  simp only [weight,Complex.ofReal_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases b i <;> simp [diag_real hu]

namespace Model
variable (s : Model)

theorem piece_int (b : α → Bool) {U : Sq α} (hu : U.PosSemidef) (ha : s.a = weight b U)
    (i k : Bool) (j : α) (y z : ℝ) :
    Integrable (fun t => U j j * s.channel i k (b j) y z t) volume := by
  apply s.f_int.mono' (continuous_const.mul (s.channel_cont _ _ _ _ _)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [Pi.mul_apply,norm_mul]
  have hw := weight_entry b hu j
  rw [← ha] at hw
  exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans (s.channel_bound _ _ _ _ _ _)

theorem relative_phase (i k : Bool) (y z t : ℝ) :
    rot (s.x i-s.x k) t * (rot (t+s.x i) y * conj (rot (t+s.x k) z)) =
      rot 1 (s.x i*y-s.x k*z) * rot (s.x i-s.x k+(y-z)) t := by
  unfold rot
  rw [← Complex.exp_conj,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  congr 1; ring

theorem fused (b : α → Bool) {U : Sq α} (hu : U.PosSemidef) (ha : s.a = weight b U)
    (i k : Bool) (y z t : ℝ) :
    ∑ j, U j j * s.channel i k (b j) y z t =
      (s.f t:ℂ) * (damping s.D (s.x i-s.x k) * rot 1 (s.x i*y-s.x k*z) *
        rot (s.x i-s.x k+(y-z)) t) := by
  rw [weight_sum b hu (fun j => s.channel i k j y z t),← ha]
  let R := rot (t+s.x i) y * conj (rot (t+s.x k) z)
  have he := congrArg Complex.ofReal (s.overlap i k t)
  calc
    _ = (((s.a false*s.factor i false t*s.factor k false t +
         s.a true*s.factor i true t*s.factor k true t):ℝ):ℂ)*s.signal i k t*R := by
          unfold channel R
          push_cast
          ring
    _ = _ := by
      rw [he,Complex.ofReal_mul,mul_assoc (s.f t:ℂ) _ (s.signal _ _ _),s.signal_exact]
      unfold R
      rw [mul_assoc (s.f t:ℂ),mul_assoc (damping _ _),s.relative_phase]
      ring

end Model
end Mediation.Twin
