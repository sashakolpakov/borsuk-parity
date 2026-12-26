module

public import BorsukParity.ProjectionLower

@[expose] public section

open Metric BorsukFormal

namespace BorsukParity.ProjectorModel

/-- For a continuous image of the two-sphere there is an antipodal pair
whose difference belongs to any prescribed subspace of codimension at most
two. Apply Borsuk–Ulam to the coordinates of the projected difference. -/
theorem two_constraints {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (W : Submodule ℝ E) (hw : Module.finrank ℝ Wᗮ ≤ 2)
    (f : EuclideanSpace ℝ (Fin 3) → E) (hf : ContinuousOn f (sphere 0 1)) :
    ∃ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f u - f (-u) ∈ W := by
  let e := (stdOrthonormalBasis ℝ Wᗮ).repr
  let c := EuclideanSpace.equiv (Fin (Module.finrank ℝ Wᗮ)) ℝ
  let g (u : EuclideanSpace ℝ (Fin 3)) :=
    c (e (Wᗮ.orthogonalProjectionOnto (f u - f (-u))))
  have hn : Set.MapsTo (fun u => -u) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (sphere 0 1) := by intro u hu; simpa using hu
  have hg : ContinuousOn g (sphere 0 1) :=
    c.continuous.comp_continuousOn (e.continuous.comp_continuousOn
      (Wᗮ.orthogonalProjectionOnto.continuous.comp_continuousOn
        (hf.sub (hf.comp continuous_neg.continuousOn hn))))
  have ho : Function.Odd g := by
    intro u
    simp only [g, neg_neg, ← neg_sub (f u), map_neg]
  obtain ⟨u, hu, hz⟩ := borsukUlam (lt_of_le_of_lt hw (by decide : 2 < 3)) g hg ho
  have he : Wᗮ.orthogonalProjectionOnto (f u - f (-u)) = 0 := by
    apply e.injective
    apply c.injective
    rw [map_zero, map_zero]
    exact hz
  exact ⟨u, hu, by simpa only [Submodule.orthogonal_orthogonal] using
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mp he⟩

end BorsukParity.ProjectorModel
