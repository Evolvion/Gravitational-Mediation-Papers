import Mediation.RidgeGaussian

/-! A raw Run with two Alice coordinates, equal Alice amplitudes, and
arbitrary pure Bob amplitudes. Both local settings are projective. -/

noncomputable section
namespace Mediation.Ridge
open scoped Matrix ComplexOrder ComplexConjugate Topology
open Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000

open Real

variable {n : ℕ}

def init (w : Fin n → ℂ) : Pair (Fin 2) (Fin n) :=
  Matrix.of fun s r => (1/2:ℂ)*w s.2 * conj (w r.2)

theorem init_sep (w : Fin n → ℂ) : Separable (init w) := by
  let z : Fin 2 → ℂ := fun _ => 1
  refine ⟨1,fun _ => (1/2:ℝ) • vecMulVec z (star z),fun _ => vecMulVec w (star w),
    fun _ => (posSemidef_vecMulVec_self_star z).smul (by norm_num : (0:ℝ) ≤ 1/2),
    fun _ => posSemidef_vecMulVec_self_star _,?_⟩
  intro i j k l
  simp [init,vecMulVec,z,Complex.real_smul]
  ring

theorem init_trace {w : Fin n → ℂ} (hw : ip w w = 1) : (init w).trace = 1 := by
  have he : ∑ i, (1/2:ℂ)*w i*conj (w i) = 1/2 := by
    calc
      _ = (1/2:ℂ)*ip w w := by
        simp only [ip,dotProduct,Pi.star_apply,Complex.star_def,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hw,mul_one]
  rw [Matrix.trace,Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [Matrix.diag_apply,init,Matrix.of_apply,he]
  ring

def raw (K : ℝ) (Y : Fin n → ℝ) (w : Fin n → ℂ) (B : Bool → Sq (Fin n))
    (hw : ip w w = 1) (hb : ∀ b, Sharp (B b)) : Run where
  m := 2
  n := n
  branch := ![false,true]
  loc := fun v => if v then K else 0
  Y := Y
  input := init w
  sep := init_sep _
  norm := init_trace hw
  A := fun b => if b then liftReal Bell.X else liftReal Bell.Z
  B := B
  ha := by
    obtain ⟨hz,hx,_⟩ := Bell.observables (√(1/2)) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    rintro (_|_)
    · exact lift_binary hz
    · exact lift_binary hx
  hb := fun b => observable (hb b).1 (hb b).2

def wave {ι : Type} (K : ℝ) (Y : ι → ℝ) (w : ι → ℂ) (t : ℝ) (i : ι) :=
  w i * rot (K*Y i) t

theorem decoherence {C K : ℝ} (hc : 0<C) (hk : K^2 = 2*C*h) :
    damping (u/C) K = (V:ℂ) := by
  have hc' : (C:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [damping,V,Complex.ofReal_exp,← Complex.ofReal_pow,hk]
  push_cast
  congr 1
  field_simp

theorem phase_transfer (K y z a b t : ℝ) :
    rot 1 ((a*K)*y-(b*K)*z) * rot (K*(a*K-b*K+(y-z))) t =
      rot ((a-b)*K^2) t * rot (K*y) (t+a) * conj (rot (K*z) (t+b)) := by
  unfold rot
  rw [← Complex.exp_conj,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  congr 1
  ring

theorem form_rev (B : Sq (Fin n)) (x y : Fin n → ℂ) :
    form B x y = ∑ i, ∑ j, conj (x j)*B j i*y i := by
  rw [form_sum,Finset.sum_comm]

theorem sum_pairs (f : ((Fin 2 × Fin n) × (Fin 2 × Fin n)) → ℂ) :
    ∑ e, f e = ∑ i, ∑ j, (f ((0,i),(0,j)) + f ((0,i),(1,j)) +
      (f ((1,i),(0,j)) + f ((1,i),(1,j)))) := by
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,Finset.sum_add_distrib]
  ring

theorem line_entry (C K : ℝ) (Y : Fin n → ℝ) (w : Fin n → ℂ) (B : Bool → Sq (Fin n))
    (hw : ip w w = 1) (hb : ∀ b, Sharp (B b)) (a b : Fin 2) (i j : Fin n) (t : ℝ) :
    line (raw K Y w B hw hb) K (u/C) ((a,i),(b,j)) t =
      (1/2:ℂ) * wave K Y w (t+(a:ℕ)) i * conj (wave K Y w (t+(b:ℕ)) j) *
       damping (u/C) ((((a:ℕ):ℝ)-(b:ℕ))*K) *
       rot ((((a:ℕ):ℝ)-(b:ℕ))*K^2) t *
       ((Bell.Z b a:ℂ)*(B false j i + B true j i)+(Bell.X b a:ℂ)*(B false j i - B true j i)) := by
  let r := raw K Y w B hw hb
  have he (a : Fin 2) : X r a = ((a:ℕ):ℝ)*K := by
    fin_cases a
    · change 0 = ((0:ℕ):ℝ)*K
      simp
    · change K = ((1:ℕ):ℝ)*K
      simp
  have hφ := phase_transfer K (Y i) (Y j) a.val b.val t
  change line r K (u/C) ((a,i),(b,j)) t = _
  simp only [line,dx,dy,action,he,wave,map_mul,sub_mul]
  simp only [r,raw,witness,init,liftReal,Matrix.of_apply,Bool.false_eq_true,ite_true,ite_false]
  simp only [sub_mul] at hφ
  let c := (1/2:ℂ)*w i*conj (w j) * damping (u/C) (((a:ℕ):ℝ)*K-(b:ℕ)*K) *
    ((Bell.Z b a:ℂ)*(B false j i + B true j i)+(Bell.X b a:ℂ)*(B false j i - B true j i))
  calc
    _ = c * (rot 1 ((((a:ℕ):ℝ)*K)*Y i-((b:ℕ)*K)*Y j) *
       rot (K*((a:ℕ)*K-(b:ℕ)*K+(Y i-Y j))) t) := by unfold c; ring
    _ = _ := by rw [hφ]; unfold c; ring

theorem raw_expr {C K : ℝ} (hc : 0<C) (hk : K^2 = 2*C*h)
    (Y : Fin n → ℝ) (w : Fin n → ℂ) (B : Bool → Sq (Fin n))
    (hw : ip w w = 1) (hb : ∀ b, Sharp (B b)) (t : ℝ) :
    (∑ e, line (raw K Y w B hw hb) K (u/C) e t) =
       bellExpr (K^2) t (wave K Y w t) (wave K Y w (t+1)) B/2 := by
  have h₀ : damping (u/C) 0 = 1 := by simp [damping]
  have h₁ := decoherence hc hk
  have h₂ : damping (u/C) (-K) = (V:ℂ) := by
    rw [← h₁,damping,damping,Complex.ofReal_neg,neg_sq]
  have h₃ : rot 0 t = 1 := by simp [rot]
  apply (sum_pairs (n:=n) (fun e => line (raw K Y w B hw hb) K (u/C) e t)).trans
  simp only [bellExpr,form_rev,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,
    Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  erw [line_entry,line_entry,line_entry,line_entry]
  simp [Bell.Z,Bell.X,h₀,h₁,h₂,h₃]
  ring

theorem raw_pay {C K : ℝ} (hc : 0<C) (hk : K^2 = 2*C*h)
    (Y : Fin n → ℝ) (w : Fin n → ℂ) (B : Bool → Sq (Fin n))
    (hw : ip w w = 1) (hb : ∀ b, Sharp (B b)) (t : ℝ) :
    conditional (raw K Y w B hw hb) K (u/C) t/2 - 1 =
       pay (K^2) t (wave K Y w t) (wave K Y w (t+1)) B := by
  rw [conditional,raw_expr hc hk,pay]
  simp
  ring

variable {ι : Type} [Fintype ι]

theorem ip_pull (e : Fin n ≃ ι) (x y : ι → ℂ) : ip (x ∘ e) (y ∘ e) = ip x y :=
  e.sum_comp (fun j => star (x j)*y j)

theorem form_pull (e : Fin n ≃ ι) (A : Sq ι) (x y : ι → ℂ) :
    form (A.submatrix e e) (x ∘ e) (y ∘ e) = form A x y := by
  rw [form_sum,form_sum]
  apply Fintype.sum_equiv e
  intro i
  exact e.sum_comp (fun j => conj (x (e i))*A (e i) j*y j)

theorem pay_pull (e : Fin n ≃ ι) (B : Bool → Sq ι) (x y : ι → ℂ) (ω t : ℝ) :
    pay ω t (x ∘ e) (y ∘ e) (fun b => (B b).submatrix e e) = pay ω t x y B := by
  simp only [pay,bellExpr,form_pull]

theorem realize [DecidableEq ι] {C K : ℝ} (hc : 0<C) (hk : K^2 = 2*C*h)
    (Y : ι → ℝ) (w : ι → ℂ) (B : Bool → Sq ι) (hw : ip w w = 1) (hb : ∀ b, Sharp (B b))
    (hwin : 0 < ∫ t, g t * pay (K^2) t (wave K Y w t) (wave K Y w (t+1)) B) :
    ∃ r : Run, r.m = 2 ∧ r.n = Fintype.card ι ∧ 2 < score r C (u/C) := by
  let e := (Fintype.equivFin ι).symm
  let B' := fun b => (B b).submatrix e e
  have hw' : ip (w ∘ e) (w ∘ e) = 1 := (ip_pull e _ _).trans hw
  have hb' (b : Bool) : Sharp (B' b) := by
    refine ⟨(hb b).1.submatrix e,?_⟩
    rw [show B' b = (B b).submatrix e e by rfl,submatrix_mul_equiv,(hb b).2,
      submatrix_one_equiv]
  refine ⟨raw K (Y ∘ e) (w ∘ e) B' hw' hb',rfl,rfl,raw_from_gaussian hk ?_⟩
  have he (t : ℝ) : conditional (raw K (Y ∘ e) (w ∘ e) B' hw' hb') K (u/C) t/2 - 1 =
      pay (K^2) t (wave K Y w t) (wave K Y w (t+1)) B := by
    rw [raw_pay hc hk]
    exact pay_pull e B (wave K Y w t) (wave K Y w (t+1)) _ _
  simp_rw [he]
  exact hwin

end Mediation.Ridge
