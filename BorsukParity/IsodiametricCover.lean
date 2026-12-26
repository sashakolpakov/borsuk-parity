module

public import BorsukParity.Centers

@[expose] public section

/-! The finite cover argument. If the mass exceeds that of D, the
outside mass is bounded below by a positive excess. But every patch
contributes at most the difference between the outside mass and its
infimum. Summing over the finite cover would improve that infimum. -/

open MeasureTheory Set
open scoped ENNReal

namespace BorsukParity.Isodiametric

theorem volume_of_cover {E ι : Type*} [MeasurableSpace E] (m : Measure E)
    {C : Set E → Prop} {Y₀ D : Set E} (h₀ : C Y₀) (hD : m D ≠ ∞)
    (U : ι → Set E) (t : Finset ι)
    (hcover : ∀ Y, C Y → Y \ D ⊆ ⋃ i ∈ t, U i)
    (hstep : ∀ Y, C Y → ∀ i, ∃ Z, C Z ∧ m.real Z = m.real Y ∧
      m.real (Z \ D) + m.real ((Y \ D) ∩ U i) ≤ m.real (Y \ D)) :
    m.real Y₀ ≤ m.real D := by
  by_contra! he
  let S := {r : ℝ | ∃ Y, C Y ∧ m.real Y = m.real Y₀ ∧ m.real (Y \ D) = r}
  have hne : S.Nonempty := ⟨_,Y₀,h₀,rfl,rfl⟩
  have hb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro r ⟨Y,_,_,rfl⟩
    exact measureReal_nonneg
  let δ := (m.real Y₀-m.real D)/((t.card:ℝ)+1)
  have hp : 0 < δ := div_pos (sub_pos.mpr he) (by positivity)
  have h : sInf S + δ ≤ sInf S := by
    apply le_csInf hne
    rintro r ⟨Y,hY,hV,rfl⟩
    have hy : sInf S ≤ m.real (Y \ D) := csInf_le hb ⟨Y,hY,hV,rfl⟩
    have hpart (i : ι) : m.real ((Y \ D) ∩ U i) ≤ m.real (Y \ D) - sInf S := by
      obtain ⟨Z,hZ,hW,h⟩ := hstep Y hY i
      have hz : sInf S ≤ m.real (Z \ D) := csInf_le hb ⟨Z,hZ,hW.trans hV,rfl⟩
      linarith only [h,hz]
    have hf : Y \ D = ⋃ i ∈ t, (Y \ D) ∩ U i := by
      apply subset_antisymm
      · intro x hx
        obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover Y hY hx)
        obtain ⟨hit,hu⟩ := mem_iUnion.mp hi
        exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hit,hx,hu⟩⟩
      · exact iUnion₂_subset fun i _ => inter_subset_left
    have hall : m.real (Y \ D) ≤ t.card * (m.real (Y \ D)-sInf S) := by
      calc
        _ = m.real (⋃ i ∈ t, (Y \ D) ∩ U i) := congrArg m.real hf
        _ ≤ ∑ i ∈ t, m.real ((Y \ D) ∩ U i) := measureReal_biUnion_finset_le t _
        _ ≤ ∑ _i ∈ t, (m.real (Y \ D)-sInf S) := Finset.sum_le_sum fun i _ => hpart i
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
    have hsub : m.real Y - m.real D ≤ m.real (Y \ D) := le_measureReal_sdiff hD
    unfold δ
    rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
    linarith only [hV,hsub,hall,hy]
  exact (lt_add_of_pos_right _ hp).not_ge h

end BorsukParity.Isodiametric
