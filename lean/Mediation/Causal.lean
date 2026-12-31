import Mediation.Geometry

/-! Theorem on integrated Gaussian records in III. All sums are over any
specified finite set of separately resolved records. -/
noncomputable section
namespace Mediation.Causal
open Mediation.Geometry
set_option maxHeartbeats 850000

structure Row where
  a : ℝ
  b : ℝ
  x : ℝ
  y : ℝ

def AA (i : Row) := i.a^2+4*i.x^2
def BB (i : Row) := i.b^2+4*i.y^2
def AB (i : Row) := i.a*i.b+4*i.x*i.y
def skew (i : Row) := i.a*i.y-i.b*i.x

theorem row_identity (i : Row) :
    AB i ^ 2+(2*|skew i|)^2 = AA i * BB i := by
  rw [mul_pow,sq_abs]
  unfold AA BB AB skew
  ring

theorem psd_row (i : Row) : PSD (AA i) (BB i) (AB i) (2*|skew i|) := by
  rw [criterion (by unfold AA; positivity) (by unfold BB; positivity)]
  exact (row_identity i).le

variable {ι : Type*}

def area (s : Finset ι) (r : ι → Row) :=
  (∑ i ∈ s, AA (r i)) * (∑ i ∈ s, BB (r i)) - (∑ i ∈ s, AB (r i)) ^ 2

def cost (s : Finset ι) (r : ι → Row) := 2 * ∑ i ∈ s, |skew (r i)|

theorem area_bound (s : Finset ι) (r : ι → Row) : cost s r ^ 2 ≤ area s r := by
  have ha : 0 ≤ ∑ i ∈ s, AA (r i) := Finset.sum_nonneg
    (fun _ _ => by unfold AA; positivity)
  have hb : 0 ≤ ∑ i ∈ s, BB (r i) := Finset.sum_nonneg
    (fun _ _ => by unfold BB; positivity)
  have h : PSD (∑ i ∈ s, AA (r i)) (∑ i ∈ s, BB (r i))
      (∑ i ∈ s, AB (r i)) (cost s r) := by
    intro x y z w
    have hh := Finset.sum_nonneg (s := s)
      (fun i _ => psd_row (r i) x y z w)
    simpa only [form, cost, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum] using hh
  unfold area
  linarith only [(criterion ha hb).mp h]

theorem local_abs (i : Row) (h : i.a*i.b=0) :
    |skew i|= |i.a*i.y|+|i.b*i.x| := by
  rcases mul_eq_zero.mp h with h|h <;> simp [skew,h]

theorem resolved (s : Finset ι) (r : ι → Row) (t : ℝ)
    (hl : ∀ i ∈ s, (r i).a*(r i).b=0)
    (hf : ∑ i ∈ s, (r i).a*(r i).y=t)
    (hb : ∑ i ∈ s, (r i).b*(r i).x=t) :
    4*|t| ≤ cost s r ∧ cost s r ≤ Real.sqrt (area s r) := by
  constructor
  · have h : (∑ i ∈ s, |skew (r i)|) =
        (∑ i ∈ s, |(r i).a*(r i).y|) + ∑ i ∈ s, |(r i).b*(r i).x| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => local_abs (r i) (hl i hi)
    have h1 := Finset.abs_sum_le_sum_abs (fun i => (r i).a*(r i).y) s
    have h2 := Finset.abs_sum_le_sum_abs (fun i => (r i).b*(r i).x) s
    rw [hf] at h1
    rw [hb] at h2
    unfold cost
    rw [h]
    linarith
  · exact Real.le_sqrt_of_sq_le (area_bound s r)

def optimal (atA : Bool) (k : ℝ) : Row :=
  let v := Real.sqrt (2*|k|)
  if atA then ⟨v,0,0,k/v⟩ else ⟨0,v,k/v,0⟩

theorem attainable (atA : Bool) (k : ℝ) :
    let i := optimal atA k
    i.a*i.b=0 ∧ i.a*i.y+i.b*i.x=k ∧ |skew i|=|k| ∧
      AA i=2*|k| ∧ BB i=2*|k| ∧ AB i=0 := by
  by_cases hk : k=0
  · cases atA <;> simp [hk,optimal,skew,AA,BB,AB]
  have hv : 0 < 2*|k| := by positivity
  have hv' := Real.sqrt_pos.mpr hv
  have h : 4*(k/Real.sqrt (2*|k|))^2 = 2*|k| := by
    rw [div_pow, Real.sq_sqrt hv.le]
    field_simp
    nlinarith [sq_abs k]
  have hh : Real.sqrt (2*|k|)*(k/Real.sqrt (2*|k|))=k :=
    mul_div_cancel₀ _ hv'.ne'
  cases atA <;> dsimp [optimal] <;> simp only [AA,BB,AB,skew,hh,h,Real.sq_sqrt hv.le,
    zero_mul,mul_zero,zero_add,add_zero,sub_zero,zero_sub,abs_neg,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,and_self]

theorem sharp (s : Finset ι) (src : ι → Bool) (k : ι → ℝ) :
    let r := fun i => optimal (src i) (k i)
    area s r = (cost s r)^2 := by
  intro r
  have ha (i : ι) : AA (r i)=2*|k i| := (attainable (src i) (k i)).2.2.2.1
  have hb (i : ι) : BB (r i)=2*|k i| := (attainable (src i) (k i)).2.2.2.2.1
  have hc (i : ι) : AB (r i)=0 := (attainable (src i) (k i)).2.2.2.2.2
  have hs (i : ι) : |skew (r i)|=|k i| := (attainable (src i) (k i)).2.2.1
  simp [area,cost,ha,hb,hc,hs,← Finset.mul_sum,pow_two]

/-- Row-level square in G+4A when evaluated on a real test vector. -/
theorem self_response (i : Row) (u v : ℝ) :
    AA i*u^2+2*AB i*u*v+BB i*v^2+
      4*(i.a*u+i.b*v)*(i.x*u+i.y*v) =
        ((i.a+2*i.x)*u+(i.b+2*i.y)*v)^2 := by
  unfold AA AB BB
  ring

end Mediation.Causal
