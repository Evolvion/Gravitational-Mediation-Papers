import Mediation.OrientationLoss
import Mediation.Contact

/-! The orientation optima in the harmonic model. The same results
hold for every family of unit zonals containing the axial family.
The Boolean flag is true at a two-orientation site. -/

noncomputable section
namespace Mediation.Harmonic
open scoped InnerProductSpace lp
open Filter Topology

def vertical : Zonal where
  z := fun _ => e 0
  cosine := 1
  inRange := by norm_num
  unit := fun _ => e_norm _
  base := by simp [e, lp.single_apply]
  recurrence := fun n => by simp [e, lp.single_apply]; ring

structure Axes where
  choices : Set Zonal
  axis : vertical ∈ choices

def permitted (A : Axes) (a : Bool) (T : Finset ℕ) (X : Pattern) : Prop :=
  a = true → ∃ Z ∈ A.choices, orthogonal T X Z

def fits (A : Axes) (p : ℕ) (a : Bool) (T : Finset ℕ) (X : Pattern) :=
  admissible p T X ∧ permitted A a T X

def scores (A : Axes) (p : ℕ) (a b : Bool) (s : ℝ) : Set ℝ :=
  {r | ∃ T X Y, fits A p a T X ∧ fits A p b T Y ∧ r = |interaction s T X Y|}

def correlation (A : Axes) (p : ℕ) (a b : Bool) (s : ℝ) := sSup (scores A p a b s)

theorem zero_score (A : Axes) (p : ℕ) (a b : Bool) (s : ℝ) : 0 ∈ scores A p a b s := by
  have hh (t : Bool) : fits A p t ∅ 0 :=
    ⟨by simp [admissible, amplitude],fun _ => ⟨vertical,A.axis,by simp [orthogonal]⟩⟩
  exact ⟨∅,0,0,hh a,hh b,by simp [interaction]⟩

theorem upper_scores {A : Axes} {p : ℕ} {a b : Bool} {s v : ℝ}
    (h : ∀ T X Y, fits A p a T X → fits A p b T Y → |interaction s T X Y| ≤ v) :
    correlation A p a b s ≤ v := by
  apply csSup_le ⟨_,zero_score _ _ _ _ _⟩
  rintro _ ⟨T,X,Y,hx,hy,rfl⟩
  exact h T X Y hx hy

theorem score_bdd (A : Axes) (p : ℕ) (a b : Bool) {s : ℝ} (hs : 2 < s) :
    BddAbove (scores A p a b s) := by
  refine ⟨kappa p s,?_⟩
  rintro _ ⟨T,X,Y,hx,hy,rfl⟩
  exact cross_bound hs hx.1 hy.1

theorem scored {A : Axes} {p : ℕ} {a b : Bool} {s : ℝ} (hs : 2 < s) {T : Finset ℕ}
    {X Y : Pattern} (hx : fits A p a T X) (hy : fits A p b T Y) :
    |interaction s T X Y| ≤ correlation A p a b s :=
  le_csSup (score_bdd _ _ _ _ hs) ⟨T,X,Y,hx,hy,rfl⟩

theorem correlation_nonneg (A : Axes) (p : ℕ) (a b : Bool) {s : ℝ} (hs : 2 < s) :
    0 ≤ correlation A p a b s :=
  le_csSup (score_bdd _ _ _ _ hs) (zero_score _ _ _ _ _)

theorem correlation_le (A : Axes) (p : ℕ) (a b : Bool) {s : ℝ} (hs : 2 < s) :
    correlation A p a b s ≤ kappa p s :=
  upper_scores fun _ _ _ hx hy => cross_bound hs hx.1 hy.1

theorem same_direction {A : Axes} {p : ℕ} {a : Bool} {s v : ℝ} (hs : 2 < s) :
    correlation A p a a s ≤ v ↔ ∀ T X, fits A p a T X → interaction s T X X ≤ v := by
  constructor
  · intro h T X hx
    exact (le_abs_self _).trans ((scored hs hx hx).trans h)
  · intro h
    apply upper_scores
    intro T X Y hx hy
    exact (interaction_mean hs T X Y).trans (by linarith only [h T X hx,h T Y hy])

theorem restriction_order (A : Axes) (p : ℕ) {s : ℝ} (hs : 2 < s) :
    correlation A p true true s ≤ correlation A p true false s ∧
      correlation A p true false s < kappa p s := by
  constructor
  · apply upper_scores
    intro T X Y hx hy
    exact scored hs hx ⟨hy.1,fun h => by contradiction⟩
  · apply lt_of_le_of_lt (b := (ceiling22 p hs + kappa p s)/2)
    · apply upper_scores
      intro T X Y hx hy
      obtain ⟨Z,_,ho⟩ := hx.2 rfl
      exact one_restricted hs hx.1 hy.1 ho
    linarith only [below_free p hs]

theorem scale_permitted {A : Axes} {a : Bool} {T : Finset ℕ} {X : Pattern}
    (hx : permitted A a T X) (f : ℕ → ℝ) :
    permitted A a T (fun i => f i • X i) := by
  intro ha
  obtain ⟨Z,hZ,ho⟩ := hx ha
  refine ⟨Z,hZ,?_⟩
  intro i hi
  rw [real_inner_smul_right, ho i hi, mul_zero]

end Mediation.Harmonic
