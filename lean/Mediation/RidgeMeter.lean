import Mediation.RidgeFocus

/-! A single pair of projective binary settings implements the finite
clock readout and all the chosen conditional four-mode reflections.
There is no selection of outcomes in this construction. -/

noncomputable section
namespace Mediation.Ridge
open scoped Matrix ComplexOrder ComplexConjugate Topology
open Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000

open scoped Kronecker
open Real Filter Set

abbrev Four := Fin 4
abbrev Paths (n : ℕ) := Fin n × Four
abbrev Family := ℝ → Bool → Sq Four
variable {n : ℕ}

def tensor (u : Fin n → ℂ) (v : Four → ℂ) (i : Paths n) := u i.1 * v i.2
def state (n : ℕ) (t : ℝ) := tensor (tag n t) (chip t)
def meter (n : ℕ) (M : Family) (b : Bool) : Sq (Paths n) :=
  ∑ i : Fin n, projector i ⊗ₖ M (clock i) b

theorem tensor_ip (x z : Fin n → ℂ) (y w : Four → ℂ) :
    ip (tensor x y) (tensor z w) = ip x z * ip y w := by
  simp only [ip,dotProduct,Fintype.sum_prod_type,Pi.star_apply,tensor,
    Complex.star_def,map_mul,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem tensor_action (A : Sq (Fin n)) (B : Sq Four) (x : Fin n → ℂ) (y : Four → ℂ) :
    (A ⊗ₖ B) *ᵥ tensor x y = tensor (A *ᵥ x) (B *ᵥ y) := by
  funext i
  simp only [tensor,mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,
    Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem chip_unit (x : ℝ) : ip (chip x) (chip x) = 1 := tag_unit (by decide) _

theorem state_unit (hn : 0<n) (x : ℝ) : ip (state n x) (state n x) = 1 := by
  rw [state,tensor_ip,tag_unit hn,chip_unit,one_mul]

theorem state_cont (i : Paths n) : Continuous fun t => state n t i := by
  unfold state tensor chip tag circle
  fun_prop

theorem meter_sharp (hn : 0<n) {M : Family} (hm : ∀ t b, Sharp (M t b)) (b : Bool) :
    Sharp (meter n M b) := by
  constructor
  · rw [IsHermitian,meter,conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [conjTranspose_kronecker,proj_adj,(hm _ _).1.eq]
  · have row (i : Fin n) :
        (projector i ⊗ₖ M (clock i) b)*meter n M b = projector i ⊗ₖ (1 : Sq Four) := by
      rw [meter,Finset.mul_sum,Finset.sum_eq_single i]
      · rw [← mul_kronecker_mul,proj_mul hn,ite_eq_left rfl,(hm _ _).2]
      · intro j _ hj
        rw [← mul_kronecker_mul,proj_mul hn,ite_eq_right hj.symm,zero_kronecker]
      · simp
    rw [meter,Finset.sum_mul]
    change (∑ i : Fin n, (projector i ⊗ₖ M (clock i) b)*meter n M b) = 1
    simp_rw [row]
    have he : (∑ i : Fin n, projector i ⊗ₖ (1 : Sq Four)) =
        (∑ i : Fin n, projector i) ⊗ₖ (1 : Sq Four) := by
      ext i j
      simp only [Matrix.sum_apply,kroneckerMap_apply,Finset.sum_mul]
    rw [he,proj_sum hn,one_kronecker_one]

theorem meter_eval (n : ℕ) (M : Family) (b : Bool) (x : ℝ) (u v : Four → ℂ) :
    form (meter n M b) (tensor (tag n x) u) (tensor (tag n x) v) =
      ∑ i : Fin n, (prob i x:ℂ)*form (M (clock i) b) u v := by
  simp only [form,ip,meter,Matrix.sum_mulVec,dotProduct_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [tensor_action]
  exact (tensor_ip _ _ _ _).trans (congrArg (fun c : ℂ => c * form (M (clock i) b) u v)
    (proj_measure i x))

def fixed (M : Family) (ω t y : ℝ) := pay ω t (chip t) (chip (t+1)) (M y)
def finitePay (M : Family) (ω : ℝ) (n : ℕ) (t : ℝ) :=
  pay ω t (state (n+1) t) (state (n+1) (t+1)) (meter (n+1) M)

theorem meter_average (M : Family) (ω t x : ℝ) (k : ℕ) (hx : tag (k+1) t = tag (k+1) x) :
    finitePay M ω k t = average (k+1) x (fixed M ω t) := by
  have he : bellExpr ω t (state (k+1) t) (state (k+1) (t+1)) (meter (k+1) M) =
      ∑ i : Fin (k+1), (prob i x:ℂ)*bellExpr ω t (chip t) (chip (t+1)) (M (clock i)) := by
    simp only [bellExpr,state,tag_period,hx,meter_eval,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold finitePay pay
  rw [he,Complex.re_sum,Finset.sum_div]
  unfold average fixed pay
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,prob_sum (Nat.succ_pos k)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_div_assoc]

theorem finitePay_cont (M : Family) (ω : ℝ) (k : ℕ) : Continuous (finitePay M ω k) := by
  apply pay_cont (A:=fun _ => meter (k+1) M) (x:=state (k+1)) (y:=fun t => state (k+1) (t+1))
    (s:=id) ω (fun _ _ _ => continuous_const) state_cont _ continuous_id
  exact fun i => (state_cont i).comp (continuous_id'.add continuous_const)

theorem finitePay_bound {M : Family} (hm : ∀ t b, Sharp (M t b)) (ω : ℝ) (k : ℕ) (t : ℝ) :
    |finitePay M ω k t| ≤ 12 :=
  pay_bound (meter_sharp (Nat.succ_pos k) hm) (state_unit (Nat.succ_pos k) _)
    (state_unit (Nat.succ_pos k) _) _ _

theorem finitePay_limit {M : Family} (hm : ∀ t b, Sharp (M t b)) (ω t : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0:ℝ) 1) (he : ∀ n : ℕ, tag n t = tag n x)
    (hc : ContinuousAt (fixed M ω t) x) :
    Tendsto (fun k : ℕ => finitePay M ω k t) atTop (𝓝 (fixed M ω t x)) := by
  have hb (y : ℝ) : |fixed M ω t y| ≤ 12 :=
    pay_bound (hm y) (chip_unit _) (chip_unit _) _ _
  apply (concentration hx hb hc).congr'
  exact Eventually.of_forall fun k => (meter_average _ _ _ _ _ (he (k+1))).symm

end Mediation.Ridge
