module

public import BorsukFormal.Basic

@[expose] public section

/-! Strict covers with prescribed multiplicity, as in §§13 and 26.
An embedding chooses distinct labels even if some of the sets coincide. -/

open Set Metric Bornology BorsukFormal

namespace BorsukParity

variable {E : Type*} [MetricSpace E] {X Y : Set E} {s n : ℕ}

/-- An `s`-fold cover of `X` by `n` sets of strictly smaller diameter. -/
def StrictMultiCover (X : Set E) (s n : ℕ) : Prop :=
  ∃ C : Fin n → Set E, (∀ i, C i ⊆ X ∧ diam (C i) < diam X) ∧
    ∀ x ∈ X, ∃ f : Fin s ↪ Fin n, ∀ j, x ∈ C (f j)

/-- For one label per point we recover the partition predicate in Chen's reduction. -/
theorem strictMultiCover_one_iff (hb : IsBounded X) :
    StrictMultiCover X 1 n ↔ StrictPartition X n := by
  constructor
  · rintro ⟨C, hC, hc⟩
    refine partition_of_strictCover (C := C) (fun i => hb.subset (hC i).1)
      (fun i => (hC i).2) (Subset.antisymm (iUnion_subset fun i => (hC i).1) ?_)
    intro x hx
    obtain ⟨f, hf⟩ := hc x hx
    exact mem_iUnion.mpr ⟨f 0, hf 0⟩
  · rintro ⟨C, _, hd, hu⟩
    refine ⟨C, fun i => ⟨hu ▸ subset_iUnion C i, hd i⟩, ?_⟩
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hu.symm ▸ hx : x ∈ ⋃ i, C i)
    exact ⟨⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩, fun _ => hi⟩

theorem StrictMultiCover.restrict (h : StrictMultiCover Y s n) (hb : IsBounded Y)
    (hsub : X ⊆ Y) (hd : diam X = diam Y) : StrictMultiCover X s n := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨fun i => C i ∩ X, fun i => ⟨inter_subset_right, ?_⟩, ?_⟩
  · rw [hd]
    exact (diam_mono inter_subset_left (hb.subset (hC i).1)).trans_lt (hC i).2
  · intro x hx
    obtain ⟨f, hf⟩ := hc x (hsub hx)
    exact ⟨f, fun j => ⟨hf j, hx⟩⟩

theorem diam_lt_of_compact {C : Set E} {D : ℝ} (hC : IsCompact C) (hD : 0 < D)
    (h : ∀ x ∈ C, ∀ y ∈ C, dist x y < D) : diam C < D := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · rwa [diam_empty]
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_dist_eq_diam_of_isCompact hC hne
  exact hxy ▸ h x hx y hy

/-- In a compact space it suffices to cover any subset containing every
diameter endpoint, provided the diameter stays the same. The neighborhood
of each point must work for all its chosen labels at once. -/
theorem StrictMultiCover.extend (h : StrictMultiCover X s n) (hY : IsCompact Y)
    (hX : X.Nonempty) (hsub : X ⊆ Y) (hd : diam X = diam Y) (hpos : 0 < diam Y)
    (hend : ∀ x ∈ Y, ∀ y ∈ Y, dist x y = diam Y → x ∈ X) :
    StrictMultiCover Y s n := by
  obtain ⟨C, hC, hc⟩ := h
  choose D U hD hdD hDY hU hCU hUD using fun i =>
    compact_thickening_within hY ((hC i).1.trans hsub) ((hC i).2.trans_eq hd)
  let V := ⋃ f : Fin s ↪ Fin n, ⋂ j, U (f j)
  have hV : IsOpen V := isOpen_iUnion fun _ => isOpen_iInter_of_finite fun _ => hU _
  have hXV : X ⊆ V := by
    intro x hx
    obtain ⟨f, hf⟩ := hc x hx
    exact mem_iUnion.mpr ⟨f, mem_iInter.mpr fun j => hCU _ (hf j)⟩
  have hgap (x : E) (hx : x ∈ Y \ V) (y : E) (hy : y ∈ Y) : dist x y < diam Y :=
    (dist_le_diam_of_mem hY.isBounded hx.1 hy).lt_of_ne fun he =>
      hx.2 (hXV (hend x hx.1 y hy he))
  refine ⟨fun i => D i ∪ (Y \ V), fun i => ⟨union_subset (hDY i) sdiff_subset, ?_⟩, ?_⟩
  · apply diam_lt_of_compact ((hD i).union (hY.diff hV)) hpos
    intro x hx y hy
    rcases hx with hx | hx
    · rcases hy with hy | hy
      · exact (dist_le_diam_of_mem (hD i).isBounded hx hy).trans_lt (hdD i)
      · rw [dist_comm]
        exact hgap y hy x (hDY i hx)
    · exact hgap x hx y (hy.elim (fun h => hDY i h) fun h => h.1)
  · intro x hx
    by_cases hxV : x ∈ V
    · obtain ⟨f, hf⟩ := mem_iUnion.mp hxV
      exact ⟨f, fun j => Or.inl (hUD _ ⟨mem_iInter.mp hf j, hx⟩)⟩
    · obtain ⟨z, hz⟩ := hX
      obtain ⟨f, _⟩ := hc z hz
      exact ⟨f, fun _ => Or.inr ⟨hx, hxV⟩⟩

end BorsukParity
