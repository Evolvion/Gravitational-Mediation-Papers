import Mediation.Geometry

/-! The common multiplier argument in Paper II. The differential reduction to
these real coordinates is analytic. The summation below allows any finite family. -/
noncomputable section
namespace Mediation.Controls
open Mediation.Geometry
set_option maxHeartbeats 1500000

theorem two_blocks {a b m : ℝ} (hb : 0 ≤ b) (ha : b ≤ a)
    (lo : b^2 ≤ m) (hi : m ≤ a^2) :
    PSD ((a-b)^2) (a^2+b^2) (a*b-m) 0 ∧
    PSD ((a+b)^2) (a^2+b^2) (-(a*b+m)) 0 := by
  have pa := hb.trans ha
  have h1 : (a*b-m)^2 ≤ (a*(a-b))^2 := by
    have hl : 0 ≤ a*(a-b)-(a*b-m) := by nlinarith [sq_nonneg (a-b)]
    have hh : 0 ≤ a*(a-b)+(a*b-m) := by linarith
    linarith only [mul_nonneg hl hh]
  have h2 : (a*b+m)^2 ≤ (a*(a+b))^2 := by
    have hl : 0 ≤ a*(a+b)-(a*b+m) := by linarith
    have hh : 0 ≤ a*(a+b)+(a*b+m) := by nlinarith [mul_nonneg pa hb]
    linarith only [mul_nonneg hl hh]
  constructor
  · rw [criterion (sq_nonneg _) (by positivity)]
    linarith only [h1,sq_nonneg (b*(a-b))]
  · rw [criterion (sq_nonneg _) (by positivity)]
    linarith only [h2,sq_nonneg (b*(a+b))]

theorem common {a b m : ℝ} (hb : 0 ≤ b) (ha : b ≤ a)
    (lo : b^2 ≤ m) (hi : m ≤ a^2) (x u y v : ℝ) :
    0 ≤ (a^2+b^2)*(x^2+u^2+y^2+v^2)-2*a*b*(2*x*y+x*v+u*y)+2*m*(x*u+y*v) := by
  obtain ⟨hl,hr⟩ := two_blocks hb ha lo hi
  have p := hl (x+y) 0 (u+v) 0
  have q := hr (x-y) 0 (u-v) 0
  unfold form at p q
  linarith only [p,q]

def row (a b c h w x u y v : ℝ) :=
  (a^2+b^2)*(x^2+u^2+y^2+v^2)-2*c*(2*h*x*y-w*(x*v+u*y))

theorem corner {a b m c h w : ℝ} (hb : 0 ≤ b) (ha : b ≤ a)
    (lo : b^2 ≤ m) (hi : m ≤ a^2) (hc : |c|=a*b)
    (hh : h=1 ∨ h= -1) (hw : w=1 ∨ w= -1) (x u y v : ℝ) :
    0 ≤ row a b c h w x u y v - 2*m*w*h*(x*u+y*v) := by
  have hs : ∃ t : ℝ, (t=1 ∨ t= -1) ∧ c=t*(a*b) := by
    rcases le_total 0 c with hp|hp
    · exact ⟨1, Or.inl rfl, by simpa [abs_of_nonneg hp] using hc⟩
    · rw [abs_of_nonpos hp] at hc
      exact ⟨-1, Or.inr rfl, by linarith only [hc]⟩
  obtain ⟨t,ht,eq⟩ := hs
  have h0 := common hb ha lo hi x (-w*h*u) (h*t*y) (-w*t*v)
  unfold row
  rw [eq]
  rcases ht with rfl|rfl <;> rcases hh with rfl|rfl <;> rcases hw with rfl|rfl <;>
    linarith only [h0]

theorem axis {a b m c h w : ℝ} (hb : 0 ≤ b) (ha : b ≤ a)
    (lo : b^2 ≤ m) (hi : m ≤ a^2) (hc : |c|=a*b)
    (hh : |h| ≤ 1) (hw : |w| ≤ 1) (x u y v : ℝ) :
    0 ≤ row a b c h w x u y v - 2*m*w*h*(x*u+y*v) := by
  obtain ⟨hn,hp⟩ := abs_le.mp hh
  obtain ⟨wn,wp⟩ := abs_le.mp hw
  have cp {r : ℝ} := corner (w:=r) hb ha lo hi hc (Or.inl (rfl : (1:ℝ)=1))
  have cm {r : ℝ} := corner (w:=r) hb ha lo hi hc (Or.inr (rfl : (-1:ℝ)= -1))
  have pp := mul_nonneg (mul_nonneg (show 0 ≤ 1+h by linarith) (show 0 ≤ 1+w by linarith))
    (cp (Or.inl rfl) x u y v)
  have pm := mul_nonneg (mul_nonneg (show 0 ≤ 1+h by linarith) (show 0 ≤ 1-w by linarith))
    (cp (Or.inr rfl) x u y v)
  have mp := mul_nonneg (mul_nonneg (show 0 ≤ 1-h by linarith) (show 0 ≤ 1+w by linarith))
    (cm (Or.inl rfl) x u y v)
  have mm := mul_nonneg (mul_nonneg (show 0 ≤ 1-h by linarith) (show 0 ≤ 1-w by linarith))
    (cm (Or.inr rfl) x u y v)
  unfold row at *
  linarith only [pp,pm,mp,mm]

theorem control_Q {ι : Type*} (F : Finset ι) (m h w : ℝ)
    (a b c x u y v : ι → ℝ)
    (hb : ∀ i ∈ F, 0 ≤ b i) (ha : ∀ i ∈ F, b i ≤ a i)
    (lo : ∀ i ∈ F, b i^2 ≤ m) (hi : ∀ i ∈ F, m ≤ a i^2)
    (hc : ∀ i ∈ F, |c i|= a i*b i) (hh : |h| ≤ 1) (hw : |w| ≤ 1)
    (hx : ∑ i ∈ F, x i*u i=0) (hy : ∑ i ∈ F, y i*v i=0) :
    0 ≤ ∑ i ∈ F, row (a i) (b i) (c i) h w (x i) (u i) (y i) (v i) := by
  have hq := Finset.sum_nonneg (s := F) (fun i hi' => axis
    (hb i hi') (ha i hi') (lo i hi') (hi i hi') (hc i hi') hh hw (x i) (u i) (y i) (v i))
  rwa [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hx,hy,
      zero_add,mul_zero,sub_zero] at hq

theorem negativity_uniform (a b c n : ℝ) (h : a^2+b^2+c^2 ≤ 1)
    (hn : 4*n ≤ |a|+|b|+|c|-1) :
    n ≤ (Real.sqrt 3-1)/4 := by
  have h1 : (|a|+|b|+|c|)^2 ≤ (3:ℝ) := by
    linarith only [h, sq_nonneg (|a|-|b|), sq_nonneg (|a|-|c|), sq_nonneg (|b|-|c|),
      sq_abs a, sq_abs b, sq_abs c]
  linarith only [hn,Real.le_sqrt_of_sq_le h1]

end Mediation.Controls
