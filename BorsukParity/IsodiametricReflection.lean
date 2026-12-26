module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Tactic.Module

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace BorsukParity

/-- An affine hyperplane reflection preserves every normalization of volume. -/
theorem reflection_preserves {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (m : Measure E) [m.IsAddHaarMeasure] (u : E) (hu : ‖u‖ = 1) (c : ℝ) :
    MeasurePreserving (fun x : E => x + (2*(c-⟪u,x⟫_ℝ)) • u) m m := by
  let L := (ℝ ∙ u)ᗮ.reflection
  have h : MeasurePreserving L m m := by
    refine ⟨L.continuous.measurable,?_⟩
    rw [Measure.isAddLeftInvariant_eq_smul m (volume : Measure E),
      Measure.map_smul, L.measurePreserving.map_eq]
    exact L.continuous.measurable.aemeasurable
  have e : (fun x : E => x + (2*(c-⟪u,x⟫_ℝ)) • u) =
      (fun x : E => x + (2*c) • u) ∘ L := by
    funext x
    simp only [Function.comp_apply,L,Submodule.reflection_orthogonal_apply,
      Submodule.reflection_singleton_apply,hu,RCLike.ofReal_one,one_pow,div_one]
    module
  rw [e]
  exact (measurePreserving_add_right m _).comp h

end BorsukParity
