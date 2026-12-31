import Mediation.TripleBatch

/-! Each component of the single-pass matrix computation agrees
exactly with its separate sum or validity test. -/

namespace Mediation.Planes.TripleNat.Batch

variable (p : Batch)

theorem fold_ok (n : ℕ) :
    (p.fold n).ok = all (-p.n) (fun j => (p.U j).valid p.Q p.a p.b) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [fold,all,validPack_eq,ih]

theorem fold_mass (n : ℕ) :
    (p.fold n).mass = accumulate (-p.n) (fun j => (p.U j).l + (p.U j).r) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [fold,accumulate,ih]
    rfl

theorem fold_out (f : TripleOut → ℕ) (hz : f ⟨0,0,0,0,0,0,0⟩ = 0)
    (ha : ∀ x y, f (addOut x y) = f x + f y) (n : ℕ) :
    f (p.fold n).out = accumulate (-p.n) (fun j => f (p.output j)) n := by
  induction n with
  | zero => exact hz
  | succ k ih => simp only [fold,accumulate,ha,ih]

theorem summed_eq (f : TripleOut → ℕ) (hz : f ⟨0,0,0,0,0,0,0⟩ = 0)
    (ha : ∀ x y, f (addOut x y) = f x + f y) :
    p.summed f = total (-p.n) (2*p.n) (fun j => f (p.output j)) :=
  p.fold_out f hz ha _

theorem mass_eq :
    p.totals.mass = total (-p.n) (2*p.n) (fun j => (p.U j).l + (p.U j).r) :=
  p.fold_mass _

end Mediation.Planes.TripleNat.Batch
