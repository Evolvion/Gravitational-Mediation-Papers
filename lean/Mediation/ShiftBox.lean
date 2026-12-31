import Mediation.PhaseShifts
import Mathlib.Algebra.Group.Fin.Basic

/-! A finite box approximates a commuting family without invoking
a joint spectral measure. At a wrap-around the orbit amplitude is set
to zero. Every surviving overlap is therefore exact. -/

noncomputable section
namespace Mediation.Field.Box
set_option maxHeartbeats 1300000
variable {α A : Type*} [DecidableEq α] {n : ℕ}

abbrev Grid (ι : Type*) (m : ℕ) := ι → Fin (m + 2)

def step (m : ℕ) (a : α) : Equiv.Perm (Grid α m) :=
  Equiv.addRight (fun b => if b = a then 1 else 0)

theorem step_apply (a b : α) (i : Grid α n) :
    step n a i b = i b + if b = a then 1 else 0 := rfl

theorem commute_step (m : ℕ) (a c : α) (i : Grid α m) :
    step m a (step m c i) = step m c (step m a i) := by
  ext j
  simp only [step_apply]
  rw [add_right_comm]

abbrev live (i : Grid α n) : Prop := ∀ j, i j ≠ 0

theorem no_wrap {a : α} {i : Grid α n} (h : live (step n a i)) :
    (step n a i a).val = (i a).val + 1 := by
  have hn := h a
  rw [step_apply,ite_eq_left rfl,Ne,Fin.ext_iff,Fin.val_zero,Fin.val_add_one] at hn
  rw [step_apply,ite_eq_left rfl,Fin.val_add_one]
  split <;> simp_all

variable [Ring A] [StarRing A]

def word (V : α → A) (L : List α) (i : Grid α n) : A :=
  (L.map fun j => V j ^ (i j).val).prod

omit [DecidableEq α] in
theorem isometry_power {x : A} (h : star x * x = 1) (k : ℕ) :
    star (x ^ k) * x ^ k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,star_mul,mul_assoc,← mul_assoc (star (x ^ k)),ih,one_mul,h]

omit [DecidableEq α] in
theorem isometry_word {V : α → A} (hv : ∀ a, star (V a) * V a = 1)
    (L : List α) (i : Grid α n) : star (word V L i) * word V L i = 1 := by
  induction L with
  | nil => simp [word]
  | cons j L ih =>
    change star (V j ^ (i j).val * word V L i) * (V j ^ (i j).val * word V L i) = 1
    rw [star_mul,mul_assoc,← mul_assoc (star (V j ^ (i j).val)),isometry_power (hv j),
      one_mul,ih]

omit [StarRing A] in
theorem advance {V : α → A} (hc : ∀ a c, Commute (V a) (V c))
    {a : α} {i : Grid α n} (hl : live (step n a i))
    {L : List α} (hd : L.Nodup) (ha : a ∈ L) :
    word V L (step n a i) = word V L i * V a := by
  induction L with
  | nil => simp at ha
  | cons j L ih =>
    change V j ^ (step n a i j).val * word V L (step n a i) =
      V j ^ (i j).val * word V L i * V a
    obtain ⟨hj,hd⟩ := List.nodup_cons.mp hd
    by_cases h : j = a
    · subst j
      have hsame : word V L (step n a i) = word V L i := by
        unfold word
        apply congrArg List.prod
        apply List.map_congr_left
        intro b hb
        have hne : b ≠ a := by rintro rfl; exact hj hb
        rw [step_apply,ite_eq_right hne,add_zero]
      have hcomm : Commute (V a) (word V L i) := by
        apply Commute.list_prod_right
        intro x hx
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
        exact (hc a b).pow_right _
      rw [no_wrap hl,hsame,pow_succ,mul_assoc,hcomm.eq,mul_assoc]
    · have hmem := (List.mem_cons.mp ha).resolve_left (Ne.symm h)
      rw [step_apply,ite_eq_right h,add_zero,ih hd hmem,mul_assoc]

variable [Fintype α]

def amplitude (V : α → A) (i : Grid α n) : A :=
  if live i then word V Finset.univ.toList i else 0

theorem exact_overlap {V : α → A} (hv : ∀ a, star (V a) * V a = 1)
    (hc : ∀ a c, Commute (V a) (V c)) (a c : α) (i : Grid α n) :
    star (amplitude V (step n c i)) * amplitude V (step n a i) =
    if live (step n a i) ∧ live (step n c i) then star (V c) * V a else 0 := by
  unfold amplitude
  by_cases ha : live (step n a i)
  · by_cases hb : live (step n c i)
    · rw [ite_eq_left hb,ite_eq_left ha,ite_eq_left ⟨ha,hb⟩,advance hc hb (Finset.nodup_toList _) (by simp),
        advance hc ha (Finset.nodup_toList _) (by simp),star_mul,mul_assoc,
        ← mul_assoc (star (word V _ i)),isometry_word hv,one_mul]
    · simp [hb]
  · simp [ha]

end Mediation.Field.Box
