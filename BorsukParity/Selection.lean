module

public import BorsukParity.Multiplicity
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

open Set Metric Bornology BorsukFormal
open scoped InnerProductSpace

namespace BorsukParity

section Metric

variable {E : Type*} [MetricSpace E] {X : Set E} {n : ℕ}

/-- Every diameter pair has at least one endpoint in one of the pieces.
The other endpoint need not belong to any piece. -/
def HitsDiameterPairs (X : Set E) (C : Fin n → Set E) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, dist x y = diam X → ∃ i, x ∈ C i ∨ y ∈ C i

/-- For a compact set, open pieces without diameter pairs can be shrunk
to strict compact pieces after adding one piece for the uncovered points. -/
theorem compactCover_of_open_hits (hX : IsCompact X) (hpos : 0 < diam X)
    {U : Fin n → Set E} (hU : ∀ i, IsOpen (U i))
    (hfree : ∀ i, ∀ x ∈ U i ∩ X, ∀ y ∈ U i ∩ X, dist x y ≠ diam X)
    (hhit : HitsDiameterPairs X U) : CompactCover X (n+1) (diam X) := by
  let R := X \ ⋃ i, U i
  have hR : diam R < diam X := by
    apply diam_lt_of_compact (hX.diff (isOpen_iUnion hU)) hpos
    intro x hx y hy
    apply (dist_le_diam_of_mem hX.isBounded hx.1 hy.1).lt_of_ne
    intro he
    obtain ⟨i, hi | hi⟩ := hhit x hx.1 y hy.1 he
    · exact hx.2 (mem_iUnion.mpr ⟨i, hi⟩)
    · exact hy.2 (mem_iUnion.mpr ⟨i, hi⟩)
  obtain ⟨D, V, hD, hd, _, hV, hRV, hVD⟩ :=
    compact_thickening_within hX sdiff_subset hR
  let W : Fin (n+1) → Set E := Fin.cases V U
  have hW (i) : IsOpen (W i) := by
    cases i using Fin.cases with
    | zero => exact hV
    | succ j => exact hU j
  have hc : X ⊆ ⋃ i, W i := by
    intro x hx
    by_cases hu : x ∈ ⋃ i, U i
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hu
      exact mem_iUnion.mpr ⟨j.succ, hj⟩
    · exact mem_iUnion.mpr ⟨0, hRV ⟨hx, hu⟩⟩
  obtain ⟨F, hXF, hF, hFW⟩ := exists_subset_iUnion_closed_subset hX.isClosed hW
    (fun _ _ => Set.toFinite _) hc
  have hK (i) : IsCompact (F i ∩ X) := hX.inter_left (hF i)
  refine ⟨fun i => F i ∩ X, fun i => ⟨hK i, ?_⟩, ?_⟩
  · cases i using Fin.cases with
    | zero =>
      have hs : F 0 ∩ X ⊆ D := fun _ hx => hVD ⟨hFW 0 hx.1, hx.2⟩
      exact (diam_mono hs hD.isBounded).trans_lt hd
    | succ j =>
      apply diam_lt_of_compact (hK j.succ) hpos
      intro x hx y hy
      exact (dist_le_diam_of_mem hX.isBounded hx.2 hy.2).lt_of_ne
        (hfree j x ⟨hFW j.succ hx.1, hx.2⟩ y ⟨hFW j.succ hy.1, hy.2⟩)
  · refine Subset.antisymm (iUnion_subset fun _ => inter_subset_right) ?_
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hXF hx)
    exact mem_iUnion.mpr ⟨i, hi, hx⟩

/-- The deterministic last-piece argument for arbitrary sets of strictly
smaller diameter. The original pieces need not be closed or disjoint. -/
theorem partition_of_diameter_hits (hX : IsCompact X) (hpos : 0 < diam X)
    {C : Fin n → Set E} (hC : ∀ i, C i ⊆ X ∧ diam (C i) < diam X)
    (hhit : HitsDiameterPairs X C) : StrictPartition X (n+1) := by
  choose D U hD hd _ hU hCU hUD using fun i =>
    compact_thickening_within hX (hC i).1 (hC i).2
  apply CompactCover.partition
  refine compactCover_of_open_hits hX hpos hU ?_ ?_
  · intro i x hx y hy
    exact ((dist_le_diam_of_mem (hD i).isBounded (hUD i hx) (hUD i hy)).trans_lt
      (hd i)).ne
  · intro x hx y hy he
    obtain ⟨i, hi⟩ := hhit x hx y hy he
    exact ⟨i, hi.imp (fun h => hCU i h) (fun h => hCU i h)⟩

end Metric

section Directions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E} {n : ℕ}

/-- One direction selects all points at which it has strictly positive
inner product with every outgoing diameter chord. -/
def selected (X : Set E) (w : E) : Set E :=
  {x | ∀ y ∈ X, dist x y = diam X → 0 < ⟪w, x - y⟫_ℝ}

theorem isOpen_selected (hX : IsCompact X) (w : E) : IsOpen (selected X w) := by
  let : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let B := {p : E × X | dist p.1 (p.2 : E) = diam X ∧ ⟪w, p.1 - (p.2 : E)⟫_ℝ ≤ 0}
  have hdist : Continuous (fun p : E × X => dist p.1 (p.2 : E)) :=
    continuous_fst.dist (continuous_subtype_val.comp continuous_snd)
  have hinner : Continuous (fun p : E × X => ⟪w, p.1 - (p.2 : E)⟫_ℝ) :=
    continuous_const.inner (continuous_fst.sub (continuous_subtype_val.comp continuous_snd))
  have hB : IsClosed B := (isClosed_eq hdist continuous_const).inter
    (isClosed_le hinner continuous_const)
  have he : selected X w = (Prod.fst '' B)ᶜ := by
    ext x
    constructor
    · rintro h ⟨⟨a, b⟩, ⟨hd, hn⟩, he⟩
      change a = x at he
      subst x
      exact (not_le_of_gt (h b b.property hd)) hn
    · intro h y hy hd
      exact lt_of_not_ge fun hn => h ⟨(x, ⟨y, hy⟩), ⟨hd, hn⟩, rfl⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace B hB).isOpen_compl

/-- A common selecting direction cannot select both ends of a diameter pair. -/
theorem selected_no_pair {x y w : E} (hx : x ∈ selected X w ∩ X)
    (hy : y ∈ selected X w ∩ X) : dist x y ≠ diam X := by
  intro he
  have hp := hx.1 y hy.2 he
  have hn := hy.1 x hx.2 ((dist_comm y x).trans he)
  rw [← neg_sub x y, inner_neg_right] at hn
  exact (not_lt_of_ge (neg_nonpos.mpr hp.le)) hn

/-- Selecting either endpoint of each chord suffices, even if different
directions are used for different chords. -/
theorem compactCover_of_selection (hX : IsCompact X) (hpos : 0 < diam X)
    {w : Fin n → E} (hhit : HitsDiameterPairs X (fun i => selected X (w i))) :
    CompactCover X (n+1) (diam X) :=
  compactCover_of_open_hits hX hpos (fun i => isOpen_selected hX (w i))
    (fun _ _ hx _ hy => selected_no_pair hx hy) hhit

/-- The deterministic count in the selection and repair argument.
Each diameter pair must be met by a selected endpoint or by a repair piece. -/
theorem partition_of_selection_and_repairs {l : ℕ} (hX : IsCompact X) (hpos : 0 < diam X)
    {w : Fin n → E} {C : Fin l → Set E} (hC : ∀ i, C i ⊆ X ∧ diam (C i) < diam X)
    (hhit : ∀ x ∈ X, ∀ y ∈ X, dist x y = diam X →
      (∃ i, x ∈ selected X (w i) ∨ y ∈ selected X (w i)) ∨
      (∃ j, x ∈ C j ∨ y ∈ C j)) :
    StrictPartition X (n+l+1) := by
  choose D U hD hd _ hU hCU hUD using fun i =>
    compact_thickening_within hX (hC i).1 (hC i).2
  let W := Fin.append (fun i => selected X (w i)) U
  apply CompactCover.partition
  refine compactCover_of_open_hits (U := W) hX hpos ?_ ?_ ?_
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [W, Fin.append_left] using isOpen_selected hX (w j)
    · simpa only [W, Fin.append_right] using hU j
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [W, Fin.append_left]
      exact fun _ hx _ hy => selected_no_pair hx hy
    · simp only [W, Fin.append_right]
      intro x hx y hy
      exact ((dist_le_diam_of_mem (hD j).isBounded (hUD j hx) (hUD j hy)).trans_lt
        (hd j)).ne
  · intro x hx y hy he
    rcases hhit x hx y hy he with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact ⟨Fin.castAdd l i, by simpa only [W, Fin.append_left] using hi⟩
    · refine ⟨Fin.natAdd n j, ?_⟩
      simp only [W, Fin.append_right]
      exact hj.imp (fun h => hCU j h) (fun h => hCU j h)

/-- A uniform selection theorem on compact sets of diameter one gives
strict partitions of all bounded positive-diameter sets in a proper space. -/
theorem partition_of_normalized_selection [ProperSpace E]
    (h : ∀ K : Set E, IsCompact K → diam K = 1 →
      ∃ w : Fin n → E, HitsDiameterPairs K (fun i => selected K (w i)))
    (hb : IsBounded X) (hpos : 0 < diam X) : StrictPartition X (n+1) := by
  refine partition_of_normalized ?_ hb hpos
  intro K hK hd
  obtain ⟨w, hw⟩ := h K hK hd
  rw [← hd]
  exact compactCover_of_selection hK (hd.symm ▸ zero_lt_one) hw

end Directions

end BorsukParity
