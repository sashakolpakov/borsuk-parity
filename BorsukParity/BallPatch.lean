module

public import BorsukParity.Asymptotic

@[expose] public section

/-! Illumination and limiting multiplicities need only the actual chords
of a patch. The estimate for arbitrary compact sets of unit vectors used
in the exponential bound implies this restricted form. -/

open Set Metric MeasureTheory

namespace BorsukParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A uniform lower bound for the polar of each nonempty patch of
outgoing diameter chords in a compact set of diameter one. -/
def BallPatchBound [MeasurableSpace E] (μ : Measure (Directions E)) (r p : ℝ) : Prop :=
  ∀ X : Set E, IsCompact X → diam X = 1 → ∀ z : E,
    (ballContacts X z r).Nonempty → p ≤ μ.real (positivePolar (ballContacts X z r))

theorem SinglePatchBound.ball [MeasurableSpace E] {μ : Measure (Directions E)}
    {r p : ℝ} (h : SinglePatchBound μ r p) : BallPatchBound μ r p := by
  intro X hX hdiam z hne
  refine h _ (compact_ballContacts hX z r) hne ?_ (ballContacts_dist hX hdiam z r)
  rintro _ ⟨⟨x,y⟩, ⟨_, hxy⟩, rfl⟩
  exact (dist_eq_norm x y).symm.trans hxy

end BorsukParity
