import Mediation.RawWitness

/-! Paper II, section on the required overlap. The physical threshold is
strictly increasing for all C ≥ 1. This proof uses neither endpoint of
the sharp numerical bracket. -/

noncomputable section
namespace Mediation.Overlap
open Set Real
set_option maxHeartbeats 3200000

def region (C : ℝ) := {D : ℝ | 0 ≤ D ∧ Wins C D}
def cut (C : ℝ) := sSup (region C)
def uStar (C : ℝ) := C * cut C
def kStar (C : ℝ) := 1 / √(1 + cut C / C)

theorem nonempty {C : ℝ} (hc : 1 ≤ C) : (region C).Nonempty :=
  ⟨0,le_rfl,win_zero hc⟩

theorem upper {C : ℝ} (hc : 1 ≤ C) : 1/C ∈ upperBounds (region C) := by
  rintro D ⟨hd,r,hr⟩
  have hp : 0 < C := by linarith
  apply (le_div_iff₀ hp).mpr
  by_contra! h
  exact hr.not_ge (coarse_bound hp.le hd (by linarith only [h]) r)

theorem cut_bounds {C : ℝ} (hc : 1 ≤ C) : 0 < cut C ∧ cut C ≤ 1/C := by
  obtain ⟨D,hD,hw⟩ := open_win (win_zero hc)
  exact ⟨hD.trans_le (le_csSup (s:=region C) ⟨_,upper hc⟩ ⟨hD.le,hw⟩),
    csSup_le (nonempty hc) (upper hc)⟩

theorem winning_iff {C D : ℝ} (hc : 1 ≤ C) (hd : 0 ≤ D) : Wins C D ↔ D < cut C := by
  constructor
  · intro h
    obtain ⟨t,ht,hw⟩ := open_win h
    exact ht.trans_le (le_csSup (s:=region C) ⟨_,upper hc⟩ ⟨hd.trans ht.le,hw⟩)
  · intro h
    obtain ⟨t,ht,he⟩ := exists_lt_of_lt_csSup (nonempty hc) h
    exact local_noise he.le ht.2

theorem uStar_lub {C : ℝ} (hc : 1 ≤ C) :
    IsLUB {u : ℝ | 0 ≤ u ∧ Wins C (u/C)} (uStar C) := by
  have hp : 0 < C := by linarith
  constructor
  · rintro u ⟨hu,hw⟩
    rw [uStar,mul_comm]
    exact (div_le_iff₀ hp).mp ((winning_iff hc (div_nonneg hu hp.le)).mp hw).le
  · intro b hb
    rw [uStar,mul_comm,← le_div_iff₀ hp]
    apply csSup_le (nonempty hc)
    rintro D ⟨hd,hw⟩
    rw [le_div_iff₀ hp]
    exact hb ⟨mul_nonneg hd hp.le,by rwa [mul_div_cancel_right₀ _ hp.ne']⟩

theorem cut_antitone : AntitoneOn cut (Ici 1) := by
  intro C hc C' hc' h
  apply csSup_le (nonempty hc')
  rintro D ⟨hd,hw⟩
  exact ((winning_iff hc hd).mp (shared h hw)).le

theorem normalized_order : AntitoneOn (fun C => uStar C / C) (Ici 1) := by
  intro C hc C' hc' h
  have hp : 0 < C := lt_of_lt_of_le zero_lt_one hc
  have hp' := hp.trans_le h
  simp only [uStar,mul_div_cancel_left₀ _ hp.ne',mul_div_cancel_left₀ _ hp'.ne']
  exact cut_antitone hc hc' h

theorem physical_threshold {C : ℝ} (hc : 1 ≤ C) :
    kStar C = 1 / √(1+uStar C/C^2) := by
  have hp : 0 < C := by linarith
  rw [kStar,uStar,show C * cut C / C^2 = cut C / C by field_simp]

theorem strictly_increasing : StrictMonoOn kStar (Ici 1) := by
  intro C hc C' hc' h
  have hp : 0 < C := lt_of_lt_of_le zero_lt_one hc
  have hp' := hp.trans h
  have hl := (cut_bounds hc).1
  have hr := (cut_bounds hc').1
  have eq : cut C' / C' < cut C / C := lt_of_le_of_lt
    (div_le_div_of_nonneg_right (cut_antitone hc hc' h.le) hp'.le)
    (div_lt_div_of_pos_left hl hp h)
  apply one_div_lt_one_div_of_lt (by positivity)
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

theorem overlap_iff {C k : ℝ} (hc : 1 ≤ C) (hk : 0 < k) (hk1 : k ≤ 1) :
    Wins C (C*(1/k^2-1)) ↔ kStar C < k := by
  have hp : 0 < C := by linarith
  have hd : 0 ≤ C*(1/k^2-1) := mul_nonneg hp.le
    (sub_nonneg.mpr ((le_div_iff₀ (by positivity : 0 < k^2)).mpr (by nlinarith)))
  have ht := (cut_bounds hc).1
  have hs : 0 < 1 + cut C/C := by positivity
  rw [winning_iff hc hd,kStar,div_lt_iff₀ (Real.sqrt_pos.mpr hs),
    mul_comm C,← lt_div_iff₀ hp,sub_lt_iff_lt_add,div_lt_iff₀ (by positivity : 0 < k^2)]
  have he : (k * √(1+cut C/C))^2 = (cut C/C+1)*k^2 := by
    rw [mul_pow,Real.sq_sqrt hs.le]
    ring
  rw [← he]
  have hpos : 0 < k * √(1+cut C/C) := by positivity
  constructor <;> intro hh <;> nlinarith only [hh,hpos]

/-- The actual, unscaled branch law from Paper II. -/
def physicalScore (r : Run) (C k : ℝ) :=
  (∑ e : Entry r, r.input e.1 e.2 * Bell.factor C k (X r e.1.1) (r.Y e.1.2)
    (X r e.2.1) (r.Y e.2.2) * witness r e).re

theorem physical_iff {C k : ℝ} (hc : 1 ≤ C) (hk : 0 < k) (hk1 : k ≤ 1) :
    (∃ r : Run, 2 < |physicalScore r C k|) ↔ kStar C < k := by
  rw [← overlap_iff hc hk hk1]
  constructor
  · rintro ⟨r,h⟩
    refine ⟨{r with loc := fun i => r.loc i * k},?_⟩
    rw [raw_score _ _ _ hk.ne']
    simpa only [physicalScore,X,witness,mul_div_cancel_right₀ _ hk.ne'] using h
  · rintro ⟨r,h⟩
    rw [raw_score _ _ _ hk.ne'] at h
    exact ⟨{r with loc := fun i => r.loc i / k},h⟩

theorem nondegenerate {C : ℝ} (hc : 1 ≤ C) : 0 < uStar C ∧ uStar C ≤ 1 ∧
    0 < kStar C ∧ kStar C < 1 := by
  have hp : 0 < C := by linarith
  obtain ⟨hpos,hb⟩ := cut_bounds hc
  have h : 1 < √(1+cut C/C) := (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).mpr
    (by linarith only [div_pos hpos hp])
  unfold uStar kStar
  refine ⟨by positivity,?_,by positivity,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hp).mp hb
  · exact (div_lt_one (by positivity)).mpr h

end Mediation.Overlap
