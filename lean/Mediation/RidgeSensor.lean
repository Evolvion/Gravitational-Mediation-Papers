import Mediation.RidgeFrame

/-! The finite register uses the tag estimate to choose the nearest
half-cell and its local reflection. No apparatus parameter depends on
the actual random momentum. -/

noncomputable section
namespace Mediation.Ridge
open scoped Matrix ComplexOrder ComplexConjugate Topology
open Matrix Mediation.Field Mediation.Overlap
set_option maxHeartbeats 3200000

open Real Filter Set

def bucket (x : ℝ) : ℕ := ⌊(step:ℝ)*x⌋₊
def sensor (ω : ℝ) : Family := fun y =>
  if y < 1/2 then block false ω y (P (bucket y)) (Q (bucket y))
  else block true ω (1-y) (P (bucket (1-y))) (Q (bucket (1-y)))

theorem bucket_eq {i : ℕ} {x : ℝ} (hx : x ∈ Ioo (node i) (node (i+1))) : bucket x = i := by
  obtain ⟨hl,hu⟩ := hx
  unfold node δ at hl hu
  rw [Nat.cast_succ] at hu
  norm_num [step] at hl hu
  unfold bucket step
  rw [Nat.floor_eq_iff (by norm_num; linarith only [hl,Nat.cast_nonneg (α:=ℝ) i])]
  norm_num
  exact ⟨by linarith only [hl],by linarith only [hu]⟩

theorem sensor_sharp (ω y : ℝ) (b : Bool) : Sharp (sensor ω y b) := by
  unfold sensor
  split <;> exact block_sharp _ _ _ _ _ _

variable {i : ℕ} {x : ℝ}

theorem sensor_pos (ω : ℝ) (hi : i < 2048) (hx : x ∈ Ioo (node i) (node (i+1))) :
    sensor ω x = block false ω x (P i) (Q i) := by
  rw [sensor,ite_eq_left (in_node hi hx).2,bucket_eq hx]

theorem sensor_neg (ω : ℝ) (hi : i < 2048) (hx : x ∈ Ioo (node i) (node (i+1))) :
    sensor ω (1-x) = block true ω x (P i) (Q i) := by
  rw [sensor,ite_eq_right (by linarith only [(in_node hi hx).2] : ¬1-x < 1/2),sub_sub_cancel,
    bucket_eq hx]

theorem block_pay (r : Bool) (ω t p q : ℝ) :
    Continuous (fun x => pay ω t (chip t) (chip (t+1)) (block r ω x p q)) :=
  pay_cont (A:=fun x => block r ω x p q) (x:=fun _ => chip t) (y:=fun _ => chip (t+1))
    (s:=fun _ => t) ω (block_cont r ω p q) (fun _ => continuous_const)
      (fun _ => continuous_const) continuous_const

theorem sensor_pos_cont (ω t : ℝ) (hi : i < 2048) (hx : x ∈ Ioo (node i) (node (i+1))) :
    ContinuousAt (fixed (sensor ω) ω t) x := by
  apply (block_pay false ω t (P i) (Q i)).continuousAt.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
  rw [fixed,sensor_pos ω hi hz]

theorem sensor_neg_cont (ω t : ℝ) (hi : i < 2048) (hx : x ∈ Ioo (node i) (node (i+1))) :
    ContinuousAt (fixed (sensor ω) ω t) (1-x) := by
  have hc : Continuous (fun z : ℝ => 1-z) := by fun_prop
  apply ((block_pay true ω t (P i) (Q i)).comp hc).continuousAt.congr_of_eventuallyEq
  have hh : ∀ᶠ z in 𝓝 (1-x), 1-z ∈ Ioo (node i) (node (i+1)) := by
    apply (hc.continuousAt (x:=1-x)).eventually
    simp only [sub_sub_cancel]
    exact Ioo_mem_nhds hx.1 hx.2
  filter_upwards [hh] with z hz
  have he := sensor_neg ω hi hz
  rw [sub_sub_cancel] at he
  rw [fixed,he]
  rfl

theorem forward_limit (ω t : ℝ) (hi : i < 2048) (hx : x ∈ Ioo (node i) (node (i+1)))
    (he : ∀ n : ℕ, tag n t = tag n x) :
    Tendsto (fun k : ℕ => finitePay (sensor ω) ω k t) atTop
      (𝓝 (pay ω t (chip t) (chip (t+1)) (block false ω x (P i) (Q i)))) := by
  have hu := in_node hi hx
  have H := finitePay_limit (sensor_sharp ω) ω t (x:=x) ⟨hu.1,by linarith only [hu.2]⟩ he
    (sensor_pos_cont ω t hi hx)
  rw [fixed,sensor_pos ω hi hx] at H
  exact H

theorem backward_limit (ω t : ℝ) (hi : i < 2048) (hx : x ∈ Ioo (node i) (node (i+1)))
    (he : ∀ n : ℕ, tag n (-t) = tag n (1-x)) :
    Tendsto (fun k : ℕ => finitePay (sensor ω) ω k (-t)) atTop
      (𝓝 (pay ω (-t) (chip (-t)) (chip (-t+1)) (block true ω x (P i) (Q i)))) := by
  have hu := in_node hi hx
  have H := finitePay_limit (sensor_sharp ω) ω (-t) (x:=1-x)
    ⟨by linarith only [hu.2],by linarith only [hu.1]⟩ he (sensor_neg_cont ω (-t) hi hx)
  rw [fixed,sensor_neg ω hi hx] at H
  exact H

theorem match_front (ω : ℝ) : Matches (finitePay (sensor ω) ω) := by
  intro i hi x hx
  obtain ⟨a,b,c,d⟩ := slot_pos x
  have h₁ := forward_limit ω (x-1) hi hx (fun n => by
    simpa only [sub_add_cancel] using (tag_period n (x-1)).symm)
  have h₂ := forward_limit ω x hi hx (fun _ => rfl)
  have h₃ := forward_limit ω (x+1) hi hx (fun n => tag_period n x)
  rw [forward ω x (x-1) _ _ 0 1 a (by rw [b,sub_add_cancel]),edge_left] at h₁
  rw [forward ω x x _ _ 1 2 b c,edge_mid] at h₂
  rw [forward ω x (x+1) _ _ 2 3 c d,edge_right] at h₃
  exact ⟨h₁,h₂,h₃⟩

theorem match_back (ω : ℝ) : Matches (fun k => mirror (finitePay (sensor ω) ω k)) := by
  intro i hi x hx
  obtain ⟨a,b,c,d⟩ := slot_neg x
  have h₁ := backward_limit ω (x-1) hi hx (fun _ => by rw [neg_sub])
  have h₂ := backward_limit ω x hi hx (fun n => by rw [← tag_period n (-x),neg_add_eq_sub])
  have h₃ := backward_limit ω (x+1) hi hx (fun n => by
    rw [← tag_period n (-(x+1)),show -(x+1)+1 = -x by ring,
      ← tag_period n (-x),neg_add_eq_sub])
  rw [backward ω x (x-1) _ _ 0 1 a b,edge_left] at h₁
  rw [backward ω x x _ _ 1 2 (by rw [b]; ring) c,edge_mid] at h₂
  rw [backward ω x (x+1) _ _ 2 3 (by rw [c]; ring) d,edge_right] at h₃
  exact ⟨h₁,h₂,h₃⟩

theorem sensor_win (ω : ℝ) :
    ∃ k : ℕ, 0 < ∫ t, g t * finitePay (sensor ω) ω k t :=
  win_integral (finitePay_cont _ _) (finitePay_bound (sensor_sharp ω) _)
    (match_front ω) (match_back ω)

end Mediation.Ridge
