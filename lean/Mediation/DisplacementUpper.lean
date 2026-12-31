import Mediation.DisplacementBasis

/-! Uniform upper coefficient for all finite controlled displacements,
including the supremum and the closed convex hull of decoded outputs. -/

noncomputable section
namespace Mediation.Displacement
open Filter Mediation.Krylov Mediation.Field Mediation.Fock
open scoped Matrix Topology
set_option maxHeartbeats 3200000

def profile (k : ℕ) (d : ℝ) :=
  (((k+1).factorial:ℝ) * d) ^ (((k+1:ℕ):ℝ)⁻¹)

def squeeze (d : ℝ) := d/(1-d)

def target (k : ℕ) : ℝ := (k+1:ℝ)/(k+2)

def Implemented (n : ℕ) (A : Channel) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (a : Points n) (w : Register n) (hw : ‖w‖ = 1) (D : Readout n E) (hD : IsDecoder D),
    A = channel a w hw D hD

theorem implemented_controlled {n : ℕ} {A : Channel} (ha : Implemented n A) :
    Controlled n A := by
  obtain ⟨E,E₁,E₂,a,w,hw,D,hD,rfl⟩ := ha
  exact controlled a w hw hD

theorem profile_pos (k : ℕ) {d : ℝ} (hd : 0 < d) : 0 < profile k d :=
  Real.rpow_pos_of_pos (by positivity) _

theorem profile_power (k : ℕ) {d : ℝ} (hd : 0 < d) :
    profile k d ^ (k+1) = ((k+1).factorial:ℝ) * d :=
  Real.rpow_inv_natCast_pow (by positivity) (by omega)

theorem profile_limit (k : ℕ) {ι : Type*} {L : Filter ι} {d : ι → ℝ}
    (hd : Tendsto d L (𝓝 0)) :
    Tendsto (fun i => profile k (d i)) L (𝓝 0) := by
  have hh := (hd.const_mul ((k+1).factorial:ℝ)).rpow_const
    (Or.inr (by positivity : 0 ≤ (((k+1:ℕ):ℝ)⁻¹)))
  rw [mul_zero,Real.zero_rpow (by positivity)] at hh
  exact hh

structure Trial (k : ℕ) where
  d : ℝ
  pos : 0 < d
  A : Channel
  B : Channel
  left : Controlled (k+2) A
  right : Controlled (k+2) B

theorem uniform_upper (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ d, 0 < d → d < η → ∀ A B, Controlled (k+2) A →
      Controlled (k+2) B → excess (finalState A B (squeeze d)) 1 ≤
        (target k + ε) * (d*profile k d) := by
  let d := Trial.d (k:=k)
  let L := comap d (𝓝 0)
  have hd : Tendsto d L (𝓝 0) := tendsto_comap
  have hp (i : Trial k) : 0 < d i := i.pos
  have h₀ : Tendsto (fun i => squeeze (d i)) L (𝓝 0) := by
    have hh := hd.div (hd.const_sub 1) (by norm_num)
    rw [zero_div] at hh
    exact hh
  have h₁ : Tendsto (fun i => squeeze (d i) / d i) L (𝓝 1) := by
    have hh := (hd.const_sub 1).inv₀ (by norm_num)
    rw [sub_zero,inv_one] at hh
    apply hh.congr'
    filter_upwards with i
    have := hp i
    rw [squeeze]
    field_simp
  have h₂ : ∀ᶠ i in L, 0 ≤ squeeze (d i) := by
    filter_upwards [hd.eventually_lt_const zero_lt_one] with i hi
    exact div_nonneg (hp i).le (sub_nonneg.mpr hi.le)
  have hh := detector_upper (A:=Trial.A) (B:=Trial.B) (k:=k)
    Trial.left Trial.right hp (fun i => profile_pos k (hp i))
    (fun i => profile_power k (hp i)) h₁ (profile_limit k hd) h₂ h₀ he
  obtain ⟨η,hη,h⟩ := Metric.eventually_nhds_iff.mp (eventually_comap.mp hh)
  refine ⟨η,hη,fun t ht htη A B ha hb => ?_⟩
  apply (div_le_iff₀ (mul_pos ht (profile_pos k ht))).mp
  exact h (show dist t 0 < η by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; exact htη)
    ⟨t,ht,A,B,ha,hb⟩ rfl

def outputs (n : ℕ) (d : ℝ) : Set (Pair Bit Bit) :=
  {Y | ∃ A B, Implemented n A ∧ Implemented n B ∧ Y = finalState A B (squeeze d)}

def mixtures (n : ℕ) (d : ℝ) := closure (convexHull ℝ (outputs n d))

def best (k : ℕ) (d : ℝ) := sSup ((fun Y => excess Y 1) '' mixtures (k+2) d)

def witness : Pair Bit Bit →ₗ[ℝ] ℝ where
  toFun Y := excess Y 1
  map_add' X Y := by simp [excess]; ring
  map_smul' t X := by simp [excess]; ring

theorem mixture_upper (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ d, 0 < d → d < η → ∀ Y ∈ mixtures (k+2) d,
      excess Y 1 ≤ (target k + ε) * (d*profile k d) := by
  obtain ⟨η,hη,hh⟩ := uniform_upper k he
  refine ⟨η,hη,fun d hd hdη => ?_⟩
  let t := (target k + ε) * (d*profile k d)
  change closure (convexHull ℝ (outputs (k+2) d)) ⊆ {Y | witness Y ≤ t}
  apply closure_minimal _ (isClosed_le witness.continuous_of_finiteDimensional continuous_const)
  apply convexHull_min _ (convex_halfSpace_le witness.isLinear t)
  rintro Y ⟨A,B,hA,hB,rfl⟩
  exact hh d hd hdη A B (implemented_controlled hA) (implemented_controlled hB)

theorem supremum_upper (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ d, 0 < d → d < η →
      best k d / (d*profile k d) ≤ target k + ε := by
  obtain ⟨η,hη,hh⟩ := mixture_upper k he
  refine ⟨η,hη,fun d hd hdη => (div_le_iff₀ (mul_pos hd (profile_pos k hd))).mpr ?_⟩
  apply Real.sSup_le
  · rintro x ⟨Y,hY,rfl⟩
    exact hh d hd hdη Y hY
  have := profile_pos k hd
  unfold target
  positivity

end Mediation.Displacement
