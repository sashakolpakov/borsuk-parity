module

public import BorsukParity.Centers
public import BorsukParity.Light
public import BorsukParity.LightBounds

@[expose] public section

open Set Metric MeasureTheory

namespace BorsukParity.TrialData

/-- The illumination column of Table 3 under the isodiametric inequality
and a uniform one-patch polar probability lower bound. -/
theorem table_illumination {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure (Directions E)} [IsProbabilityMeasure μ]
    {m : Measure E} [m.IsAddHaarMeasure] {X : Set E}
    (a : LightRow) (ha : a ∈ lightRows) (hd : Module.finrank ℝ E = a.d)
    (hvol : Isodiametric m) (hpolar : SinglePatchBound μ a.r a.p)
    (hX : IsCompact X) (hcv : Convex ℝ X) (hw : HasConstantWidth X)
    (hpos : 0 < diam X) :
    ∃ w : Fin a.lights → Directions E,
      ∀ x ∈ frontier X, ∃ i, ∃ t : ℝ, 0 < t ∧ x + t • (w i : E) ∈ interior X := by
  obtain ⟨hr, hr', hp, hp', hk, hle⟩ := a.bounds ha
  obtain ⟨w, hw'⟩ := illumination_of_single_patch (d := a.d) hr hr' hp hp' hpolar
    (fun _ hK hD => by rw [← hd]; exact center_law hvol hr hK hD)
    a.trials hX hcv hw hpos
  let n := 2*a.trials + ⌊(1+1/(2*a.r))^a.d * (1-2*a.p)^a.trials⌋₊
  let i₀ : Fin n := ⟨0, by unfold n; omega⟩
  let pad (i : Fin a.lights) : Fin n := if h : i.val < n then ⟨i.val,h⟩ else i₀
  refine ⟨w ∘ pad, fun x hx => ?_⟩
  obtain ⟨i, t, ht, hi⟩ := hw' x hx
  have he : pad (Fin.castLE hle i) = i := by
    unfold pad
    rw [dite_eq_left (show (Fin.castLE hle i).val < n from i.isLt)]
    rfl
  exact ⟨Fin.castLE hle i, t, ht, by simpa only [Function.comp_apply, he] using hi⟩

end BorsukParity.TrialData
