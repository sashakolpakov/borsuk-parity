module

public import BorsukParity.Centers

@[expose] public section

/-! Move a measurable part M of Y to its unoccupied reflected copy.
The mass stays constant. If moving never leaves D and the points of U
always move into D, the outside mass decreases by at least the old
outside mass in U. -/

open MeasureTheory Set
open scoped ENNReal

namespace BorsukParity.Isodiametric

variable {E : Type*} [MeasurableSpace E] {m : Measure E} {Y M D U : Set E}

theorem move_mass {f : E → E} (hi : Function.Involutive f) (hf : MeasurePreserving f m m)
    (hY : m Y ≠ ∞) (hm : MeasurableSet M) (hd : MeasurableSet D)
    (hs : M ⊆ Y) (hdis : Disjoint Y (f ⁻¹' M))
    (hstay : ∀ x ∈ M, x ∈ D → f x ∈ D)
    (hmove : ∀ x ∈ Y, x ∈ U → x ∈ M ∧ f x ∈ D) :
    let Z := (Y \ M) ∪ (f ⁻¹' M)
    m.real Z = m.real Y ∧ m.real (Z \ D) + m.real ((Y \ D) ∩ U) ≤ m.real (Y \ D) := by
  intro Z
  have hM := measure_ne_top_of_subset hs hY
  have hN := hf.measure_preimage hm.nullMeasurableSet
  constructor
  · unfold Z
    rw [measureReal_union (hdis.mono_left sdiff_subset) (hf.measurable hm)
      (measure_ne_top_of_subset sdiff_subset hY) (hN.trans_ne hM),
      hf.measureReal_preimage hm.nullMeasurableSet, measureReal_sdiff hs hm hY,sub_add_cancel]
  let A := M \ f ⁻¹' D
  let T := (Y \ D) ∩ U
  have ha : MeasurableSet A := hm.diff (hf.measurable hd)
  have he : (f ⁻¹' M) \ D = f ⁻¹' A := by
    ext x
    simp only [mem_sdiff,mem_preimage,A,hi x]
  have ha' : A ⊆ (Y \ D) ∩ M := by
    intro x hx
    exact ⟨⟨hs hx.1,fun h => hx.2 (hstay x hx.1 h)⟩,hx.1⟩
  have ht : T ⊆ (Y \ D) ∩ M := fun x hx => ⟨hx.1,(hmove x hx.1.1 hx.2).1⟩
  have hd' : Disjoint A T := disjoint_left.mpr fun x hx hy => hx.2 (hmove x hy.1.1 hy.2).2
  have ho := measure_ne_top_of_subset (show (Y \ D) ∩ M ⊆ M from inter_subset_right) hM
  have h : m.real ((f ⁻¹' M) \ D) + m.real T ≤ m.real ((Y \ D) ∩ M) := by
    rw [he,hf.measureReal_preimage ha.nullMeasurableSet,← measureReal_union' hd' ha
      (measure_ne_top_of_subset ha' ho) (measure_ne_top_of_subset ht ho)]
    exact measureReal_mono (union_subset ha' ht) ho
  have hsplit : Z \ D = ((Y \ D) \ M) ∪ ((f ⁻¹' M) \ D) := by
    ext x
    simp only [Z,mem_union,mem_sdiff]
    tauto
  rw [hsplit]
  apply (add_le_add (measureReal_union_le _ _) le_rfl).trans
  rw [add_assoc]
  exact (add_le_add le_rfl h).trans_eq (measureReal_sdiff_add_inter hm
    (measure_ne_top_of_subset sdiff_subset hY))

end BorsukParity.Isodiametric
