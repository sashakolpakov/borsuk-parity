module

public import BorsukParity.ProjectorNine
public import BorsukParity.ProjectorSeven
public import BorsukParity.BalancedLower

@[expose] public section

/-! Exact partition counts at high rank and a reduction of the remaining
projection upper bound to the three intermediate ranks. -/

open Set Metric BorsukFormal

namespace BorsukParity.ProjectorModel

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : V → E}

/-- Every projection of rank at least six needs exactly one more piece
than the dimension of its image. -/
def ExactHighRanks (C : Set E) : Prop :=
  ∀ W : Submodule ℝ E, 6 ≤ Module.finrank ℝ W →
    StrictPartition (W.starProjection '' C) (Module.finrank ℝ W + 1) ∧
    ∀ n, StrictPartition (W.starProjection '' C) n → Module.finrank ℝ W + 1 ≤ n

theorem high_ranks (h : ProjectorModel p) (he : Module.finrank ℝ E = 8)
    (hc : StrictPartition (p '' sphere (0 : V) 1) 9) :
    ExactHighRanks (p '' sphere (0 : V) 1) := by
  intro W hw
  have hr := W.finrank_le
  constructor
  · rcases show Module.finrank ℝ W = 6 ∨ Module.finrank ℝ W = 7 ∨
        Module.finrank ℝ W = 8 by omega with h6|h7|h8
    · rw [h6]
      exact h.rank_six he W h6
    · rw [h7]
      exact h.rank_seven he W h7
    rw [h8]
    have ht := Submodule.eq_top_of_finrank_eq (h8.trans he.symm)
    have hi : (W.starProjection : E → E) = id := by
      funext x
      exact Submodule.starProjection_eq_self_iff.mpr (by rw [ht]; trivial)
    rwa [hi,image_id]
  intro n hn
  have hcov := (strictMultiCover_one_iff (h.compact.image W.starProjection.continuous).isBounded).mpr hn
  have := h.high_rank_bound he W hw 1 n le_rfl hcov
  omega

def IntermediateRanks (C : Set E) : Prop :=
  ∀ W : Submodule ℝ E, 3 ≤ Module.finrank ℝ W → Module.finrank ℝ W ≤ 5 →
    (∃ u ∈ W, ¬ BalancedScore C u) →
    StrictPartition (W.starProjection '' C) (Module.finrank ℝ W + 1)

theorem projectionBound_intermediate (h : ProjectorModel p)
    (he : ExactHighRanks (p '' sphere (0 : V) 1)) :
    ProjectionBound (p '' sphere (0 : V) 1) ↔ IntermediateRanks (p '' sphere (0 : V) 1) := by
  rw [h.projectionBound_unbalanced]
  refine ⟨fun hp W hw _ => hp W hw,?_⟩
  intro hp W hw hu
  rcases lt_or_ge (Module.finrank ℝ W) 6 with hr|hr
  · exact hp W hw (by omega) hu
  exact (he W hr).1

namespace Columns

theorem high_ranks_exact : ExactHighRanks source :=
  model.high_ranks column_dimension nine_partition

theorem remaining_projections : ProjectionBound source ↔ IntermediateRanks source :=
  model.projectionBound_intermediate high_ranks_exact

end Columns
end BorsukParity.ProjectorModel
