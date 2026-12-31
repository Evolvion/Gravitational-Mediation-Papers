import Mediation.Partner

/-! Strict ordering at every separation, extending the weak first
comparison in Paper I. The only required axes are a vertical axis
and a horizontal one. The final theorem holds at every target in
the open unit interval and for every positive degree cutoff. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

theorem penalty_exists {M μ : ℝ} (h : μ < M) (hM : 0 < M) :
    ∃ c : ℝ, 0 ≤ c ∧ 0 < M * (2*c-c^2)/2 - c * μ := by
  refine ⟨(M-μ)/M, (div_pos (sub_pos.mpr h) hM).le,?_⟩
  have he : M * (2*((M-μ)/M)-((M-μ)/M)^2)/2 - (M-μ)/M * μ = (M-μ)^2/(2*M) := by
    field_simp
    ring
  rw [he]
  exact div_pos (sq_pos_of_pos (sub_pos.mpr h)) (by positivity)

theorem two_strict {A : Axes} (hor : hasHorizontal A) {p : ℕ} (hp : 0 < p)
    {s : ℝ} (hs : 2 < s) : correlation A p true true s < correlation A p true false s := by
  let M := correlation A p true false s
  let μ := dipoleNorm p (radius hs)
  have hμ : 0 ≤ μ := norm_nonneg _
  have hlt : μ < M := (dipole_barrier hor hp hs).trans_le (restriction_order A p hs).1
  obtain ⟨c,hc,hγ⟩ := penalty_exists hlt (correlation_pos A hp true false hs)
  let γ := M * (2*c-c^2)/2 - c * μ
  change 0 < γ at hγ
  have hpos : 0 < γ + μ := add_pos_of_pos_of_nonneg hγ hμ
  obtain ⟨r,hr,hax⟩ := axial_cone (A := A) hp hs
  apply lt_of_le_of_lt (b := (γ*r + μ*M)/(γ+μ))
  · apply (same_direction hs).mpr
    intro T X hx
    apply (le_div_iff₀ hpos).mpr
    have hu : interaction s T X X + γ * amplitude T (transverse X) ≤ M :=
      tradeoff hs hx hc
    have hv : interaction s T X X ≤ r + μ * amplitude T (transverse X) := by
      rw [split_value]
      exact add_le_add (hax _ _ hx) (transverse_bound hs hx.1)
    linarith only [mul_le_mul_of_nonneg_left hu hμ, mul_le_mul_of_nonneg_left hv hγ.le]
  · change _ < M
    apply (div_lt_iff₀ hpos).mpr
    linarith only [mul_lt_mul_of_pos_left (show r < M from hr) hγ]

theorem strict_orientations {A : Axes} (hor : hasHorizontal A) {p : ℕ} (hp : 0 < p)
    {s : ℝ} (hs : 2 < s) :
    correlation A p true true s < correlation A p true false s ∧
    correlation A p true false s < correlation A p false false s ∧
    correlation A p false false s = kappa p s := by
  rw [free_pair A p hs]
  exact ⟨two_strict hor hp hs,(restriction_order A p hs).2,rfl⟩

theorem strict_crossings {A : Axes} (hor : hasHorizontal A) {p : ℕ} (hp : 0 < p)
    {v : ℝ} (hv : 0 < v) (hv' : v < 1) :
    ∃ c22 c23 c33,
      orientationTransition A p true true v c22 ∧
      orientationTransition A p true false v c23 ∧
      orientationTransition A p false false v c33 ∧
      transition p v c33 ∧ c22 < c23 ∧ c23 < c33 := by
  obtain ⟨x,y,z,hx,hy,hz,hk,_,h⟩ := ordered A hp hv hv'
  refine ⟨x,y,z,hx,hy,hz,hk,?_,h⟩
  exact (hy.2.2 x hx.1).1.mp (hx.2.1.symm.trans_lt (two_strict hor hp hx.1))

end Mediation.Harmonic
