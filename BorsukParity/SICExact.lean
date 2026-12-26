module

public import BorsukParity.SICFrame
public import BorsukParity.SICLines

@[expose] public section

namespace BorsukParity.SIC

/-- The zero positions in a score vector whose other entries are all one half. -/
def ExactZeros {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (s : I → E) (Z : Finset I) : Prop :=
  ∃ y ∈ C, ∀ i, score s y i = if i ∈ Z then 0 else 1/2

end BorsukParity.SIC
