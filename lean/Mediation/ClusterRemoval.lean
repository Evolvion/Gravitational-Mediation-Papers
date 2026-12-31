import Mediation.ClusterMask

/-! A proper cluster uses at least one fewer coordinate. Remove an unused
label isometrically, then apply the lower-dimensional response estimate. -/

noncomputable section
namespace Mediation.Krylov
open Finset Mediation.Fock
set_option maxHeartbeats 2600000

variable {n : ℕ} {a : Points (n+1)} {v : Register (n+1)} {δ : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Register (n+1) →ₗ[ℂ] E}

def insert (j : Idx (n+1)) : Register n →ₗ[ℂ] Register (n+1) where
  toFun w := WithLp.toLp 2 (Fin.insertNth (α:=fun _ => ℂ) j 0 w.ofLp)
  map_add' x y := by
    ext i
    by_cases h : i = j
    · subst i
      simp
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
    simp
  map_smul' c w := by
    ext i
    by_cases h : i = j
    · subst i
      simp
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
    simp

theorem norm_insert (j : Idx (n+1)) (v : Register n) : ‖insert j v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succAbove _ j]
  simp [insert]

def dropLabel (j : Idx (n+1)) (v : Register (n+1)) : Register n :=
  WithLp.toLp 2 fun i => v (j.succAbove i)

theorem drop_bound (j : Idx (n+1)) (v : Register (n+1)) :
    ‖dropLabel j v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_succAbove (fun i => ‖v i‖^2) j]
  exact le_add_of_nonneg_left (sq_nonneg _)

def dropPoints (j : Idx (n+1)) (a : Points (n+1)) (s : Finset (Idx (n+1))) : Points n :=
  fun i => if j.succAbove i ∈ s then a (j.succAbove i) else 0

theorem drop_eq {s : Finset (Idx (n+1))} {j : Idx (n+1)} (hj : j ∉ s)
    (a : Points (n+1)) (v : Register (n+1)) (p h : ℕ) :
    insert j (label (dropPoints j a s) (dropLabel j (mask s v)) p h) =
      label a (mask s v) p h := by
  ext i
  by_cases h' : i = j
  · subst i
    simp [label,insert,mask_apply,hj]
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h'
  by_cases hl : j.succAbove l ∈ s <;> simp [label,insert,dropLabel,dropPoints,mask_apply,hl]

theorem reduced_words {a : Points n} {v : Register n} {D : Register n →ₗ[ℂ] E} {e : ℝ}
    (hn : 0 < n) (hδ : smallRadius n δ) (ha : ∀ i, ‖a i‖ ≤ δ)
    (hv : ‖v‖ ≤ 1) (hD : ∀ w, ‖D w‖ ≤ ‖w‖)
    (hm : ∀ l, l ≤ n → ‖sampled a v D 0 l‖ ≤ Real.sqrt e) (p h : ℕ) :
    ‖sampled a v D p h‖ ≤ Real.sqrt e + leading n δ * scale n e := by
  obtain ⟨U,H⟩ := exists_adapted a v
  have hd := (norm_nonneg _).trans (ha 0)
  let C (j : Idx n) := D ((‖v‖:ℂ) • colVec U j)
  have he : word C (reduced a U) = sampled a v D := by
    funext p j
    rw [sampled,← recover_label H,map_sum]
    simp only [word,view,C,map_smul]
  have hc (j : Idx n) : ‖C j‖ ≤ 1 := by
    apply (hD _).trans
    rw [norm_smul,colVec_norm H.unit,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),mul_one]
    exact hv
  have hm' : Moments (reduced a U) C e := by
    intro i
    have hh := hm i.val (by omega)
    rw [← he,word,chainOp,pow_zero,Matrix.one_mul] at hh
    have hl : (1:ℝ) ≤ i.val.factorial := by exact_mod_cast Nat.factorial_pos i.val
    exact hh.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _)
      (by simpa using Real.sqrt_le_sqrt hl))
  by_cases hz : 0 < p+h
  · rw [← he]
    exact ((positive_word (reduced_form H ha) hδ C p h hz).trans
      (weighted_bound hn (reduced_form H ha) hδ hm' hc)).trans
        (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  rw [show p = 0 by omega,show h = 0 by omega]
  exact (hm 0 (Nat.zero_le _)).trans
    (le_add_of_nonneg_right (mul_nonneg (leading_nonneg n hd) (scale_nonneg _ _)))

def clusterCost (n : ℕ) (δ e : ℝ) := price (n+1) δ ^ 2 * e

def clusterNorm (n : ℕ) (δ e : ℝ) :=
  Real.sqrt (clusterCost n δ e) + leading n δ * scale n (clusterCost n δ e)

theorem cluster_words {S : Idx (n+1) → Finset (Idx (n+1))}
    (hn : 0 < n) (hd : 0 < δ) (hδ : smallRadius n δ) (hs : Partition a δ S)
    (i : Idx (n+1)) {A : Channel} (hv : ‖v‖ ≤ 1) (hD : ∀ w, ‖D w‖ ≤ ‖w‖)
    (h : Hits A (sampled (shifted a (a i)) v D)) (p l : ℕ) :
    ‖sampled (shifted a (a i)) (mask (S i) v) D p l‖ ≤ clusterNorm n δ (vacuum A) := by
  obtain ⟨j,hj⟩ := hs.proper i
  let b := shifted a (a i)
  let s := S i
  have he (p l : ℕ) : sampled (dropPoints j b s) (dropLabel j (mask s v))
      (D.comp (insert j)) p l = sampled b (mask s v) D p l := by
    rw [sampled,LinearMap.comp_apply,drop_eq hj,sampled]
  change ‖sampled b (mask s v) D p l‖ ≤ _
  rw [← he]
  apply reduced_words hn hδ
  · intro l
    unfold dropPoints
    split
    next h' => exact hs.near i _ h'
    rw [norm_zero]
    exact hd.le
  · exact (drop_bound j _).trans ((mask_bound _ _).trans hv)
  · intro w
    exact (hD _).trans_eq (norm_insert j w)
  · intro l hl
    rw [he,clusterCost,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (price_nonneg _ hd)]
    exact cluster_moment hd hδ.1 hs i h l (by omega)

end Mediation.Krylov
