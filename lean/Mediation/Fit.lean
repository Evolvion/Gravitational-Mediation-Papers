import Mediation.Projection

/-! Factorization of nonnegative 2 x 2 data, in squared coordinates.
The inverse uses an explicit singular direction and treats all sparse cases.
The conversion back to physical angles and the four-outcome construction are in the text. -/
noncomputable section
namespace Mediation.Fit
set_option maxHeartbeats 1600000

def contraction (a b c d : ℝ) :=
  ∀ x y : ℝ, (a*x+b*y)^2+(c*x+d*y)^2 ≤ x^2+y^2

def factors (a b c d P X Y u v : ℝ) :=
  0 ≤ P ∧ P ≤ 1 ∧ 0 ≤ X ∧ X ≤ 1 ∧ 0 ≤ Y ∧ Y ≤ 1 ∧
  0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
  a^2=P*X*u ∧ b^2=P*Y*(1-u) ∧ c^2=P*(1-X)*v ∧ d^2=P*(1-Y)*(1-v)

theorem direction (L R H : ℝ) (hh : 0 < H) :
    ∃ t : ℝ, 0 < t ∧ H+R*t=(L+H*t)*t := by
  let d := Real.sqrt ((L-R)^2+4*H^2)
  have he : d^2=(L-R)^2+4*H^2 := Real.sq_sqrt (by positivity)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hp : L-R<d := by nlinarith
  refine ⟨(d-(L-R))/(2*H),div_pos (by linarith) (by linarith),?_⟩
  field_simp
  linarith only [he]

theorem positive_inverse {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hH : 0 < a*b+c*d)
    (left : 0 < a ∨ 0 < b) (right : 0 < c ∨ 0 < d) (h : contraction a b c d) :
    ∃ P X Y u v : ℝ, factors a b c d P X Y u v ∧ (b*c ≤ a*d ↔ Y ≤ X) := by
  obtain ⟨t,ht,eq⟩ := direction (a^2+c^2) (b^2+d^2) (a*b+c*d) hH
  let r := a+b*t
  let s := c+d*t
  let P := a*r+c*s
  have hr : 0 < r := by unfold r; rcases left with hx|hx <;> positivity
  have hs : 0 < s := by unfold s; rcases right with hx|hx <;> positivity
  have hp : 0 < P := by
    have hg : 0 < a ∨ 0 < c := by
      by_contra! h'
      have hl := le_antisymm h'.1 ha
      have hh := le_antisymm h'.2 hc
      simp [hl,hh] at hH
    unfold P
    rcases hg with hx|hx <;> positivity
  have he : b*r+d*s=P*t := by unfold P r s; linarith only [eq]
  have h1 : P ≤ 1 := by
    have hu := h 1 t
    have hid : r^2+s^2=P*(1+t^2) := by
      have hh := congrArg (fun w : ℝ => w*t) he
      unfold P r s at *
      linarith only [hh]
    have hq : r^2+s^2 ≤ 1+t^2 := by simpa [r,s] using hu
    apply le_of_mul_le_mul_right _ (show 0 < 1+t^2 by positivity)
    linarith only [hid,hq]
  refine ⟨P,a*r/P,b*r/(P*t),a/r,c/s,?_,?_⟩
  · have hy : 1-b*r/(P*t)=d*s/(P*t) := by
      field_simp
      linarith only [he]
    have hx : 1-a*r/P=c*s/P := by field_simp; unfold P; ring
    have hu : 1-a/r=b*t/r := by field_simp; unfold r; ring
    have hv : 1-c/s=d*t/s := by field_simp; unfold s; ring
    refine ⟨hp.le,h1,by positivity,?_,by positivity,?_,by positivity,?_,by positivity,?_,
      ?_,?_,?_,?_⟩
    · exact sub_nonneg.mp (hx.symm ▸ (by positivity : 0 ≤ c*s/P))
    · exact sub_nonneg.mp (hy.symm ▸ (by positivity : 0 ≤ d*s/(P*t)))
    · exact sub_nonneg.mp (hu.symm ▸ (by positivity : 0 ≤ b*t/r))
    · exact sub_nonneg.mp (hv.symm ▸ (by positivity : 0 ≤ d*t/s))
    · field_simp
    · rw [hu]; field_simp
    · rw [hx]; field_simp
    · rw [hy,hv]; field_simp
  · have heq : a*r/P-b*r/(P*t)=(a*d-b*c)*(r*s/(P^2*t)) := by
      field_simp
      have h' := congrArg (fun w : ℝ => a*w) he
      unfold P at *
      linarith only [h']
    rw [← sub_nonneg, ← sub_nonneg (a := a*r/P), heq]
    exact (mul_nonneg_iff_of_pos_right (by positivity : 0 < r*s/(P^2*t))).symm

theorem frobenius_inverse {a b c d : ℝ} (h : a^2+b^2+c^2+d^2 ≤ 1) :
    ∃ P X u v : ℝ, factors a b c d P X X u v := by
  let r := a^2+b^2
  let s := c^2+d^2
  have hr : 0 ≤ r := by unfold r; positivity
  have hs : 0 ≤ s := by unfold s; positivity
  have split (p q : ℝ) :
      ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ (p^2+q^2)*u=p^2 ∧ (p^2+q^2)*(1-u)=q^2 := by
    by_cases hz : p^2+q^2=0
    · refine ⟨0,le_rfl,zero_le_one,?_,?_⟩ <;> nlinarith [sq_nonneg p,sq_nonneg q]
    have hp : 0 < p^2+q^2 := by positivity
    refine ⟨p^2/(p^2+q^2),by positivity, (div_le_iff₀ hp).mpr (by nlinarith),
      mul_div_cancel₀ _ hz,?_⟩
    rw [mul_sub,mul_one,mul_div_cancel₀ _ hz]
    ring
  obtain ⟨u,hu,hu',hu1,hu2⟩ := split a b
  obtain ⟨v,hv,hv',hv1,hv2⟩ := split c d
  have hd : r+s ≤ 1 := by unfold r s; linarith
  have h0 : 0 ≤ r/(r+s) := by positivity
  have h1 : r/(r+s) ≤ 1 := by
    rcases (add_nonneg hr hs).eq_or_lt with hz|hz
    · simp [← hz]
    exact (div_le_iff₀ hz).mpr (by linarith)
  have hX : (r+s)*(r/(r+s))=r := by
    rcases (add_nonneg hr hs).eq_or_lt with hz|hz
    · rw [← hz,zero_mul]; linarith
    exact mul_div_cancel₀ _ hz.ne'
  have hY : (r+s)*(1-r/(r+s))=s := by rw [mul_sub,hX]; ring
  refine ⟨r+s,r/(r+s),u,v,add_nonneg hr hs,hd,h0,h1,h0,h1,hu,hu',hv,hv',?_⟩
  rw [hX,hY]
  exact ⟨hu1.symm,hu2.symm,hv1.symm,hv2.symm⟩


theorem row_support {P X Y r s u : ℝ} (hP : 0 ≤ P) (h1 : P ≤ 1) (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (hu : 0 ≤ u) (hv : u ≤ 1)
    (hr : r^2=P*X*u) (hs : s^2=P*Y*(1-u)) (a b : ℝ) :
    (a*r+b*s)^2 ≤ a^2*X+b^2*Y := by
  have ha : 0 ≤ a^2*P*X*(1-u) := by have := sub_nonneg.mpr hv; positivity
  have hb : 0 ≤ b^2*P*Y*u := by positivity
  have he : (2*a*b*r*s)^2 ≤ (a^2*P*X*(1-u)+b^2*P*Y*u)^2 := by
    have hh := congrArg (fun w : ℝ => 4*a^2*b^2*w) (congrArg₂ (· * ·) hr hs)
    linarith only [hh,sq_nonneg (a^2*P*X*(1-u)-b^2*P*Y*u)]
  have hx := le_of_sq_le_sq he (add_nonneg ha hb)
  linarith only [hx,congrArg (fun w : ℝ => a^2*w) hr,congrArg (fun w : ℝ => b^2*w) hs,
    mul_le_mul_of_nonneg_right h1 (show 0 ≤ a^2*X+b^2*Y by positivity)]

theorem positive_support {p q r s P X Y u v : ℝ} (hf : factors p q r s P X Y u v)
    (h : Y ≤ X) {a b c d : ℝ} (hd : (a*d)^2 ≤ (b*c)^2) :
    (a*p+b*q+(c*r+d*s))^2 ≤ a^2+b^2+(c^2+d^2) := by
  obtain ⟨hP,h1,hX,hX',hY,hY',hu,hu',hv,hv',hp,hq,hr,hs⟩ := hf
  let L := a^2+b^2
  let K := c^2+d^2
  let R := a*p+b*q
  let T := c*r+d*s
  have hL : 0 ≤ L := by unfold L; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hR : R^2 ≤ a^2*X+b^2*Y := row_support hP h1 hX hY hu hu' hp hq a b
  have hT : T^2 ≤ c^2*(1-X)+d^2*(1-Y) := row_support hP h1 (sub_nonneg.mpr hX')
    (sub_nonneg.mpr hY') hv hv' hr hs c d
  have rL : R^2 ≤ L := by
    unfold L
    linarith only [hR,mul_le_mul_of_nonneg_left hX' (sq_nonneg a),
      mul_le_mul_of_nonneg_left hY' (sq_nonneg b)]
  have tK : T^2 ≤ K := by
    unfold K
    linarith only [hT,mul_nonneg (sq_nonneg c) hX, mul_nonneg (sq_nonneg d) hY]
  change (R+T)^2 ≤ L+K
  rcases hL.eq_or_lt with hz|hh
  · have : R=0 := by nlinarith
    simpa [← hz,this] using tK
  rcases hK.eq_or_lt with hz|hp'
  · have : T=0 := by nlinarith
    simpa [← hz,this] using rL
  have hsum : K*R^2+L*T^2 ≤ L*K := by
    have hr' := mul_le_mul_of_nonneg_left hR hK
    have ht' := mul_le_mul_of_nonneg_left hT hL
    unfold L K at *
    linarith only [hr', ht',mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hd)]
  apply le_of_mul_le_mul_left _ (mul_pos hh hp')
  linarith only [mul_le_mul_of_nonneg_left hsum (add_nonneg hL hK),sq_nonneg (K*R-L*T)]

theorem positive_mixture {ι : Type*} (F : Finset ι) (wt p q r s P X Y u v : ι → ℝ)
    (hw : ∀ i ∈ F, 0 ≤ wt i) (hsum : ∑ i ∈ F, wt i=1)
    (hf : ∀ i ∈ F, factors (p i) (q i) (r i) (s i) (P i) (X i) (Y i) (u i) (v i))
    (h : ∀ i ∈ F, Y i ≤ X i)
    (a b c d : ℝ) (ha : a=∑ i ∈ F, wt i*p i) (hb : b=∑ i ∈ F, wt i*q i)
    (hc : c=∑ i ∈ F, wt i*r i) (hd : d=∑ i ∈ F, wt i*s i)
    (hdet : (a*d)^2 ≤ (b*c)^2) : a^2+b^2+(c^2+d^2) ≤ 1 := by
  let S := a^2+b^2+(c^2+d^2)
  have he : S ≤ Real.sqrt S := by
    have hh := Finset.sum_le_sum (s := F) (fun i hi =>
      mul_le_mul_of_nonneg_left
        (Real.le_sqrt_of_sq_le (positive_support (hf i hi) (h i hi) hdet)) (hw i hi))
    have me (i : ι) : wt i*(a*p i+b*q i+(c*r i+d*s i)) =
        a*(wt i*p i)+b*(wt i*q i)+(c*(wt i*r i)+d*(wt i*s i)) := by ring
    simp only [me,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,hsum,one_mul,
      ← ha,← hb,← hc,← hd] at hh
    unfold S
    simpa only [pow_two] using hh
  have hn : 0 ≤ S := by unfold S; positivity
  have hh := Real.sq_sqrt hn
  change S ≤ 1
  nlinarith

end Mediation.Fit
