import Mediation.Projection

/-! Masking, assignment of a binary trial score, and the conditional tail
comparison on an arbitrary history tree. No independence across trials is used. -/
noncomputable section
namespace Mediation.Decision
open Mediation.Record ComplexConjugate
set_option maxHeartbeats 1300000

/-- Character orthogonality for a pair of arbitrary output coordinates. -/
theorem mask (a b c d x y z w : ℂ) :
    (conj (a+b+c+d)*(x+y+z+w)+conj (a-b+c-d)*(x-y+z-w)+
     conj (a+b-c-d)*(x+y-z-w)+conj (a-b-c+d)*(x-y-z+w))/4 =
     conj a*x + conj b*y + conj c*z + conj d*w := by
  simp only [map_add,map_sub]
  ring

theorem calm (z : Four) (h : 16*twist z ≤ mass z^2/50) :
    read z ≤ 1.010 * mass z := by
  have hp := mass_nonneg z
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h, phase_bound z, sq_nonneg (mass z)]

theorem any_flip (z : Four) : read z ≤ 1.415 * mass z := by
  have h : Real.sqrt 2 ≤ 1.415 := (Real.sqrt_le_iff).mpr (by norm_num)
  exact (le_abs_self _).trans ((quantum z).trans (mul_le_mul_of_nonneg_right h (mass_nonneg z)))

theorem score {ι κ : Type*} (F : Finset ι) (G : Finset κ)
    (x : ι → Four) (y : κ → Four) (ell : ℝ)
    (hi : ∀ i ∈ F, 16*twist (x i) ≤ mass (x i)^2/50)
    (hn : ∑ i ∈ F, mass (x i)=1-ell) (hl : ∑ j ∈ G, mass (y j)=ell) :
    (∑ i ∈ F, read (x i))+(∑ j ∈ G, read (y j)) ≤ 1.010+0.405*ell := by
  have h0 := Finset.sum_le_sum (s:=F) (fun i h => calm (x i) (hi i h))
  have h1 := Finset.sum_le_sum (s:=G) (fun j _ => any_flip (y j))
  rw [← Finset.mul_sum,hn] at h0
  rw [← Finset.mul_sum,hl] at h1
  linarith

def pass (observed leakage : ℝ) :=
  (800/881)*(1/2+observed/4)+(81/881)*(1-leakage)

theorem null_probability (h ell m y : ℝ) (hs : h ≤ 1.010+0.405*ell)
    (hb : m ≤ h+0.005) (hc : ell ≤ y+0.005) : pass m y ≤ 0.777 := by
  unfold pass
  linarith

theorem reference_probability (h ell : ℝ) (hs : 1.0621 ≤ h) (hl : ell ≤ 0.015) :
    0.7857 ≤ pass h ell := by
  unfold pass
  linarith

inductive Trial where
  | done
  | step (p : ℝ) (yes no : Trial)

def valid (l u : ℝ) : ℕ → Trial → Prop
  | 0, .done => True
  | n+1, .step p y z => l ≤ p ∧ p ≤ u ∧ valid l u n y ∧ valid l u n z
  | _, _ => False

def mix (p a b : ℝ) := p*a+(1-p)*b

def reached : Trial → ℕ → ℝ
  | .done, 0 => 1
  | .done, _+1 => 0
  | .step _ _ _, 0 => 1
  | .step p y z, k+1 => mix p (reached y k) (reached z (k+1))

/-- The probability of at least k passes on the constant-p trial tree. -/
def binomial : ℝ → ℕ → ℕ → ℝ
  | _, _, 0 => 1
  | _, 0, _+1 => 0
  | p, n+1, k+1 => mix p (binomial p n k) (binomial p n (k+1))

theorem mix_mono {p x y a b : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (h : x ≤ a) (g : y ≤ b) : mix p x y ≤ mix p a b :=
  add_le_add (mul_le_mul_of_nonneg_left h hp)
    (mul_le_mul_of_nonneg_left g (sub_nonneg.mpr hu))

theorem ordered (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (n k : ℕ) :
    binomial p n (k+1) ≤ binomial p n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binomial]
  | succ n ih =>
    cases k with
    | zero =>
      rw [binomial,binomial,binomial]
      have h := ih 0
      rw [binomial] at h
      unfold mix
      nlinarith
    | succ k =>
      rw [binomial,binomial]
      exact mix_mono h0 h1 (ih k) (ih (k+1))

theorem conditional_tail {l u : ℝ} (hl : 0 ≤ l) (hu : u ≤ 1) (hle : l ≤ u)
    (n : ℕ) (t : Trial) (h : valid l u n t) (k : ℕ) :
    binomial l n k ≤ reached t k ∧ reached t k ≤ binomial u n k := by
  induction n generalizing t k with
  | zero =>
    cases t with
    | done => cases k <;> simp [reached,binomial]
    | step => contradiction
  | succ n ih =>
    cases t with
    | done => contradiction
    | step p y z =>
      obtain ⟨hlp,hpu,hy,hz⟩ := h
      cases k with
      | zero => simp [binomial,reached]
      | succ k =>
        rw [reached,binomial,binomial]
        obtain ⟨a,b⟩ := ih y hy k
        obtain ⟨c,d⟩ := ih z hz (k+1)
        have h0 := hl.trans hlp
        have h1 := hpu.trans hu
        constructor
        · apply le_trans _ (mix_mono h0 h1 a c)
          unfold mix
          linarith only [mul_nonneg (sub_nonneg.mpr hlp)
            (sub_nonneg.mpr (ordered l hl (hle.trans hu) n k))]
        · apply le_trans (mix_mono h0 h1 b d)
          unfold mix
          linarith only [mul_nonneg (sub_nonneg.mpr hpu)
            (sub_nonneg.mpr (ordered u (hl.trans hle) hu n k))]

end Mediation.Decision
