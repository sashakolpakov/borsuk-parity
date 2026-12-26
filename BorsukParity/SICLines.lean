module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Disjoint
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.Ring.Fin

@[expose] public section

/-! The nine labels form an affine plane over the field of three elements.
For disjoint lines one is the successor of the other in its parallel class. -/

namespace BorsukParity.SIC

abbrev I := Fin 3 × Fin 3

def line (m : Option (Fin 3)) (k : Fin 3) : Finset I :=
  match m with
  | none => Finset.univ.filter fun i => i.1 = k
  | some j => Finset.univ.filter fun i => i.2 = k + j*i.1

theorem line_card : ∀ m k, (line m k).card = 3 := by decide +kernel

theorem parallel : ∀ m k n l, Disjoint (line m k) (line n l) →
    m = n ∧ (l = k+1 ∨ k = l+1) := by decide +kernel

theorem next_disjoint : ∀ m k, Disjoint (line m k) (line m (k+1)) := by decide +kernel

end BorsukParity.SIC
