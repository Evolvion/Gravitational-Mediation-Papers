import Mediation.TwinAncilla
import Mediation.TwinCommuting

/-! For each hidden momentum p the two Alice factors and Bob start
in U ⊗ U ⊗ W. Three diagonal sandwiches give the extension. The
positive factors U, W are arbitrary and need not be rank one. -/

noncomputable section
namespace Mediation.Twin
open scoped NNReal Matrix ComplexOrder ComplexConjugate Kronecker
open Real MeasureTheory ProbabilityTheory Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000

namespace Model
variable (s : Model)


variable {α β : Type}

def entry (i j : Bool) (p y : ℝ) (r : Fin 3) : ℂ :=
  (s.factor i j (p+s.x j):ℂ) * rot (p+s.x j+s.x i) y * s.aux i j p r

def code (b : α → Bool) (Y : β → ℝ) (p : ℝ) (r : Fin 3) (z : (α × α) × β) :=
  s.entry (b z.1.1) (b z.1.2) p (Y z.2) r

def channel (i k j : Bool) (y z t : ℝ) :=
  ((s.factor i j t * s.factor k j t:ℝ):ℂ) * s.signal i k t *
    (rot (t+s.x i) y * conj (rot (t+s.x k) z))

theorem entry_swap (i j : Bool) (p y : ℝ) (r : Fin 3) :
    s.entry i j p y r = s.entry j i p y r := by
  rw [entry,entry,factor,factor,s.amp_symm,s.aux_symm,add_right_comm p (s.x j) (s.x i)]

theorem entry_pair (i k j : Bool) (y z p : ℝ) :
    ∑ r : Fin 3, s.entry i j p y r * conj (s.entry k j p z r) =
      s.channel i k j y z (p+s.x j) := by
  unfold channel
  rw [← s.links,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  simp only [entry,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  ring

theorem channel_cont (i k j : Bool) (y z : ℝ) : Continuous (s.channel i k j y z) := by
  have hf := s.factor_cont
  have hh := s.signal_cont
  unfold channel rot
  fun_prop

theorem channel_bound (i k j : Bool) (y z t : ℝ) :
    s.a j * ‖s.channel i k j y z t‖ ≤ s.f t := by
  have hf := s.factor_nonneg i j t
  have hg := s.factor_nonneg k j t
  rw [channel,norm_mul,norm_mul,norm_mul,RCLike.norm_conj,rot_unit,rot_unit,
    one_mul,mul_one,Complex.norm_of_nonneg (mul_nonneg hf hg),← mul_assoc]
  apply (mul_le_of_le_one_right (mul_nonneg (s.ha j) (mul_nonneg hf hg))
    (s.signal_bound i k t)).trans
  linarith only [s.factor_le i j t,s.factor_le k j t,
    mul_nonneg (s.ha j) (sq_nonneg (s.factor i j t-s.factor k j t))]

variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def extension (b : α → Bool) (Y : β → ℝ) (U : Sq α) (W : Sq β) (p : ℝ) : Joint α β :=
  ∑ r : Fin 3, shifted ((U ⊗ₖ U) ⊗ₖ W) (fun z => conj (s.code b Y p r z))

theorem positive (b : α → Bool) (Y : β → ℝ) {U : Sq α} {W : Sq β} (hu : U.PosSemidef)
    (hw : W.PosSemidef) (p : ℝ) : (s.extension b Y U W p).PosSemidef :=
  posSemidef_sum _ fun _ _ => shifted_positive ((hu.kronecker hu).kronecker hw) _

theorem entry_joint (b : α → Bool) (Y : β → ℝ) (U : Sq α) (W : Sq β) (p : ℝ)
    (a j k l : α) (v w : β) :
    s.extension b Y U W p ((a,j),v) ((k,l),w) =
      U a k * U j l * W v w *
        ∑ r : Fin 3, s.entry (b a) (b j) p (Y v) r * conj (s.entry (b k) (b l) p (Y w) r) := by
  simp only [extension,Matrix.sum_apply,shifted_entry,starRingEnd_self_apply,
    kronecker_apply,code,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem symmetry (b : α → Bool) (Y : β → ℝ) (U : Sq α) (W : Sq β) (p : ℝ) :
    Symmetric (s.extension b Y U W p) := by
  intro a j k l v w
  rw [s.entry_joint,s.entry_joint,mul_comm (U a k) (U j l)]
  simp_rw [s.entry_swap (b a) (b j),s.entry_swap (b k) (b l)]

theorem compression (b : α → Bool) (Y : β → ℝ) (U : Sq α) (W : Sq β) (p : ℝ)
    (a k : α) (v w : β) :
    marginal (s.extension b Y U W p) (a,v) (k,w) =
      U a k * W v w * ∑ j, U j j * s.channel (b a) (b k) (b j) (Y v) (Y w) (p+s.x (b j)) := by
  rw [marginal,Matrix.of_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [s.entry_joint,s.entry_pair]
  ring

end Model
end Mediation.Twin
