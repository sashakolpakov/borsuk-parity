module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

/-! Relative phases in units of one seventh of a full turn. -/

namespace BorsukParity.Phase

def Window (x y : ℝ) : Prop :=
  |x| ≤ 5/3 ∧ |y| ≤ 5/3 ∧ |x-y| ≤ 5/3

noncomputable def phase (z : ℝ) : ℂ :=
  Complex.exp (((2*Real.pi/7*z : ℝ) : ℂ) * Complex.I)

/-- A common rotation leaves the two relative phases and all projectors unchanged. -/
def Fits (j : Fin 7) (z : Fin 3 → ℂ) : Prop :=
  ∃ x y : ℝ, Window x y ∧ ∃ u : ℂ, ‖u‖ = 1 ∧
    z 0 = (‖z 0‖:ℂ)*u*phase (j.val+x) ∧
    z 1 = (‖z 1‖:ℂ)*u*phase (3*j.val+y) ∧ z 2 = (‖z 2‖:ℂ)*u

end BorsukParity.Phase
