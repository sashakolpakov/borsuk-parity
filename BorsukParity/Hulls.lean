module

public import BorsukParity.Multiplicity
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Closure (§17) and convex hulls (§26). We work with the closed convex
hull so that compactness follows directly from boundedness in a proper space. -/

open Set Metric Bornology BorsukFormal
open scoped InnerProductSpace

namespace BorsukParity

section Closure

variable {E : Type*} [MetricSpace E] {X : Set E} {s n : ℕ}

/-- With finitely many labels the locus where at least `s` closed pieces
overlap is closed. All labels on a point in the closure hold simultaneously. -/
theorem strictMultiCover_closure_iff (hb : IsBounded X) :
    StrictMultiCover (closure X) s n ↔ StrictMultiCover X s n := by
  constructor
  · exact fun h => h.restrict hb.closure subset_closure (diam_closure X).symm
  rintro ⟨C, hC, hc⟩
  refine ⟨fun i => closure (C i), fun i => ⟨closure_mono (hC i).1, ?_⟩, ?_⟩
  · rw [diam_closure, diam_closure]
    exact (hC i).2
  · let V := ⋃ f : Fin s ↪ Fin n, ⋂ j, closure (C (f j))
    have hV : IsClosed V :=
      isClosed_iUnion_of_finite fun _ => isClosed_iInter fun _ => isClosed_closure
    have hsub : X ⊆ V := by
      intro x hx
      obtain ⟨f, hf⟩ := hc x hx
      exact mem_iUnion.mpr ⟨f, mem_iInter.mpr fun j => subset_closure (hf j)⟩
    intro x hx
    obtain ⟨f, hf⟩ := mem_iUnion.mp (closure_minimal hsub hV hx)
    exact ⟨f, mem_iInter.mp hf⟩

theorem strictPartition_closure_iff (hb : IsBounded X) :
    StrictPartition (closure X) n ↔ StrictPartition X n := by
  rw [← strictMultiCover_one_iff hb.closure, ← strictMultiCover_one_iff hb,
    strictMultiCover_closure_iff hb]

end Closure

section Hull

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X Y : Set E} {s n : ℕ}

/-- A diameter endpoint of the closed convex hull is already in the
compact generating set. Maximize the functional in the chord direction
on the generators. Its maximum bounds the whole hull, and the ball about
the other endpoint has a unique support point in that direction. -/
theorem hull_endpoint_mem (hX : IsCompact X) (hne : X.Nonempty) {x y : E}
    (hx : x ∈ closure (convexHull ℝ X)) (hy : y ∈ closure (convexHull ℝ X))
    (hxy : dist x y = diam (closure (convexHull ℝ X))) : x ∈ X := by
  let L := innerₗ E (x - y)
  have hL : Continuous L := continuous_const.inner continuous_id
  obtain ⟨z, hz, hm⟩ := hX.exists_isMaxOn hne hL.continuousOn
  have hsupport : L x ≤ L z :=
    closure_minimal (convexHull_min (show X ⊆ {w | L w ≤ L z} from fun _ hw => hm hw)
      (convex_halfSpace_le L.isLinear _)) (isClosed_le hL continuous_const) hx
  have hzy : dist z y ≤ dist x y := by
    rw [hxy]
    exact dist_le_diam_of_mem (isBounded_convexHull.mpr hX.isBounded).closure
      (subset_closure (subset_convexHull ℝ X hz)) hy
  have hinner : ⟪x - y, x - z⟫_ℝ ≤ 0 := by
    rw [inner_sub_right]
    exact sub_nonpos.mpr hsupport
  have hsq := pow_le_pow_left₀ dist_nonneg hzy 2
  rw [dist_eq_norm, dist_eq_norm, ← (show x - y - (x - z) = z - y by rw [sub_sub_sub_cancel_left]),
    norm_sub_sq_real (x - y) (x - z)] at hsq
  have hzero : ‖x - z‖ = 0 := by nlinarith only [hsq, hinner]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm ▸ hz

variable [ProperSpace E]

/-- Covers of any intermediate set have exactly the same feasible
multiplicities and label counts, with the diameter measured on that set. -/
theorem strictMultiCover_hull_iff (hX : IsCompact X) (hpos : 0 < diam X)
    (hXY : X ⊆ Y) (hY : Y ⊆ closure (convexHull ℝ X)) :
    StrictMultiCover Y s n ↔ StrictMultiCover X s n := by
  have hK := (isBounded_convexHull.mpr hX.isBounded).isCompact_closure
  have hd : diam (closure (convexHull ℝ X)) = diam X := by
    rw [diam_closure, convexHull_diam]
  have he : diam Y = diam X := le_antisymm ((diam_mono hY hK.isBounded).trans_eq hd)
    (diam_mono hXY (hK.isBounded.subset hY))
  have hne : X.Nonempty := by
    rcases X.eq_empty_or_nonempty with rfl | h
    · simp [diam_empty] at hpos
    · exact h
  constructor
  · exact fun h => h.restrict (hK.isBounded.subset hY) hXY he.symm
  · intro h
    have hk := h.extend hK hne (hXY.trans hY) hd.symm (hpos.trans_eq hd.symm)
      (fun _ hx _ hy hxy => hull_endpoint_mem hX hne hx hy hxy)
    exact hk.restrict hK.isBounded hY (he.trans hd.symm)

theorem strictPartition_hull_iff (hX : IsCompact X) (hpos : 0 < diam X)
    (hXY : X ⊆ Y) (hY : Y ⊆ closure (convexHull ℝ X)) :
    StrictPartition Y n ↔ StrictPartition X n := by
  have hb := (isBounded_convexHull.mpr hX.isBounded).closure.subset hY
  rw [← strictMultiCover_one_iff hb, ← strictMultiCover_one_iff hX.isBounded,
    strictMultiCover_hull_iff hX hpos hXY hY]

end Hull

end BorsukParity
