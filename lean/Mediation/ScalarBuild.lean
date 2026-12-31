import Mediation.ScalarReady

/-! Eager construction of a rule with the optional integer iteration.
Storing the array once is useful for execution. The logical interface
remains pointwise choose and the proof is independent of the number of
iterations. -/

namespace Mediation.Planes.ScalarTest
open Mediation.Cell (indices pop splineError)
set_option maxHeartbeats 2600000

def prepare (Q : ℕ) (n m : ℤ) (p r : ℕ) (f : ℤ → ℕ) (A steps : ℕ) : Data :=
  let values := updates Q n m p r f A steps
  ⟨Q,n,m,p,r,f,lookup m values⟩

theorem prepare_eq (Q : ℕ) (n m : ℤ) (p r : ℕ) (f : ℤ → ℕ) (A steps : ℕ) :
    prepare Q n m p r f A steps =
      Data.mk Q n m p r f (choose Q n m p r f A steps) := rfl

theorem prepare_valid (Q : ℕ) (n m : ℤ) (p r : ℕ) (f : ℤ → ℕ) (A steps : ℕ)
    (hq : Q=10^24) (hn : 0 < n) (hm : 0 < m) (hp : 0 < p) (hr : 0 < r)
    (off : ∀ j ∉ indices m, f j = 0) :
    (prepare Q n m p r f A steps).Valid :=
  Data.selected _ _ _ _ _ _ _ _ hq hn hm hp hr off

end Mediation.Planes.ScalarTest
