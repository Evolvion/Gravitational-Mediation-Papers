import Mediation.Fit

noncomputable section
namespace Mediation.Fit
set_option maxHeartbeats 1300000

theorem contractible {a b c d P X Y u v : ℝ} (h : factors a b c d P X Y u v) :
    contraction a b c d := by
  obtain ⟨hP,h1,hX,hX',hY,hY',hu,hu',hv,hv',ha,hb,hc,hd⟩ := h
  intro x y
  have r := row_support hP h1 hX hY hu hu' ha hb x y
  have s := row_support hP h1 (sub_nonneg.mpr hX') (sub_nonneg.mpr hY')
    hv hv' hc hd x y
  linarith only [r,s]

theorem high_inverse {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : contraction a b c d) (big : 1 < a^2+b^2+(c^2+d^2)) :
    ∃ P X Y u v : ℝ, factors a b c d P X Y u v ∧ (b*c ≤ a*d ↔ Y ≤ X) := by
  have col1 := h 1 0
  have col2 := h 0 1
  norm_num at col1 col2
  have left : 0 < a ∨ 0 < b := by
    by_contra! h'
    have h1 := le_antisymm h'.1 ha
    have h2 := le_antisymm h'.2 hb
    subst a b
    have := h c d
    nlinarith
  have right : 0 < c ∨ 0 < d := by
    by_contra! h'
    have h1 := le_antisymm h'.1 hc
    have h2 := le_antisymm h'.2 hd
    subst c d
    have := h a b
    nlinarith
  by_cases hh : 0 < a*b+c*d
  · exact positive_inverse ha hb hc hd hh left right h
  have h1 : a*b=0 := by linarith [mul_nonneg ha hb,mul_nonneg hc hd]
  have h2 : c*d=0 := by linarith [mul_nonneg ha hb,mul_nonneg hc hd]
  rcases mul_eq_zero.mp h1 with ha'|hb' <;>
      rcases mul_eq_zero.mp h2 with hc'|hd'
  · subst a c; norm_num at big; linarith
  · subst a d
    have hb' : 0 < b := left.resolve_left (lt_irrefl _)
    have hc' : 0 < c := right.resolve_right (lt_irrefl _)
    refine ⟨1,0,1,1-b^2,c^2,?_,?_⟩
    · norm_num [factors] at *
      exact ⟨by linarith, by nlinarith, sq_nonneg _,by linarith⟩
    · norm_num [not_le.mpr (mul_pos hb' hc')]
  · subst b c
    refine ⟨1,1,0,a^2,1-d^2,?_,?_⟩
    · norm_num [factors] at *
      exact ⟨sq_nonneg _,by linarith,by linarith,by nlinarith⟩
    · simp [mul_nonneg ha hd]
  · subst b d; norm_num at big; linarith

theorem signed_region {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (∃ P X Y u v, factors a b c d P X Y u v) ↔ contraction a b c d := by
  constructor
  · rintro ⟨_,_,_,_,_,h⟩
    exact contractible h
  · intro h
    rcases le_or_gt (a^2+b^2+(c^2+d^2)) 1 with h1|h1
    · obtain ⟨P,X,u,v,hf⟩ := frobenius_inverse (a:=a) (b:=b) (c:=c) (d:=d) (by linarith)
      exact ⟨P,X,X,u,v,hf⟩
    · obtain ⟨P,X,Y,u,v,hf,_⟩ := high_inverse ha hb hc hd h h1
      exact ⟨P,X,Y,u,v,hf⟩

theorem positive_region {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (∃ P X Y u v, factors a b c d P X Y u v ∧ Y ≤ X) ↔
      contraction a b c d ∧ (a*d < b*c → a^2+b^2+(c^2+d^2) ≤ 1) := by
  constructor
  · rintro ⟨P,X,Y,u,v,hf,hr⟩
    refine ⟨contractible hf, ?_⟩
    intro ht
    have hi := positive_support hf hr (a:=a) (b:=b) (c:=c) (d:=d)
      (pow_le_pow_left₀ (mul_nonneg ha hd) ht.le 2)
    nlinarith
  · rintro ⟨h,hc'⟩
    rcases le_or_gt (a^2+b^2+(c^2+d^2)) 1 with h1|h1
    · obtain ⟨P,X,u,v,hf⟩ := frobenius_inverse (a:=a) (b:=b) (c:=c) (d:=d) (by linarith)
      exact ⟨P,X,X,u,v,hf,le_rfl⟩
    · obtain ⟨P,X,Y,u,v,hf,hs⟩ := high_inverse ha hb hc hd h h1
      have hm : b*c ≤ a*d := le_of_not_gt (fun hl => not_lt_of_ge (hc' hl) h1)
      exact ⟨P,X,Y,u,v,hf,hs.mp hm⟩

end Mediation.Fit
