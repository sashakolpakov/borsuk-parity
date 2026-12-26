module

public import BorsukParity.IsodiametricMirror
public import BorsukParity.IsodiametricMove
public import BorsukParity.IsodiametricReflection

@[expose] public section

/-! Polarization toward the origin. A point moves only when it lies
beyond the mirror and its reflected partner is absent. This preserves
volume and does not increase diameter or the bounding radius. -/

open MeasureTheory Metric Set
open scoped InnerProductSpace ENNReal

namespace BorsukParity.Isodiametric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {b B R c : ℝ} {u : E} {Y : Set E}

/-- The class of competitors need only consist of measurable sets. -/
structure Body (b R : ℝ) (Y : Set E) : Prop where
  meas : MeasurableSet Y
  bound : Y ⊆ closedBall 0 R
  pair : ∀ x ∈ Y, ∀ y ∈ Y, dist x y ≤ 2*b

private def moving (Y : Set E) (u : E) (c : ℝ) :=
  {x | x ∈ Y ∧ c < ⟪u,x⟫_ℝ ∧ mirror u c x ∉ Y}

private theorem cross_distance (hY : Body b R Y) (hu : ‖u‖ = 1) {x y : E}
    (hx : x ∈ Y \ moving Y u c) (hy : mirror u c y ∈ moving Y u c) :
    dist x y ≤ 2*b := by
  rcases le_or_gt ⟪u,x⟫_ℝ c with h | h
  · have he := mirror_dist_le hu hy.2.1 h
    rw [mirror_twice hu c y,dist_comm y] at he
    exact he.trans (hY.pair _ hy.1 _ hx.1)
  · have hm : mirror u c x ∈ Y := by
      by_contra hn
      exact hx.2 ⟨hx.1,h,hn⟩
    rw [← mirror_dist hu c x y]
    exact hY.pair _ hm _ hy.1

variable [BorelSpace E]

private theorem moving_measurable (h : MeasurableSet Y) (u : E) (c : ℝ) :
    MeasurableSet (moving Y u c) := by
  have h' : IsOpen {x : E | c < ⟪u,x⟫_ℝ} := isOpen_lt continuous_const (by fun_prop)
  exact h.inter (h'.measurableSet.inter (((mirror_continuous u c).measurable h).compl))

private theorem polarized_body (hY : Body b R Y) (hu : ‖u‖ = 1) (hc : 0 ≤ c) :
    Body b R ((Y \ moving Y u c) ∪ (mirror u c ⁻¹' moving Y u c)) := by
  have hm := moving_measurable hY.meas u c
  refine ⟨(hY.meas.diff hm).union ((mirror_continuous u c).measurable hm),?_,?_⟩
  · rintro x (hx | hx)
    · exact hY.bound hx.1
    · change mirror u c x ∈ moving Y u c at hx
      have he := mirror_norm hu hc hx.2.1
      rw [mirror_twice hu c x] at he
      exact mem_closedBall_zero_iff.mpr (he.trans (mem_closedBall_zero_iff.mp (hY.bound hx.1)))
  · rintro x (hx | hx) y (hy | hy)
    · exact hY.pair x hx.1 y hy.1
    · exact cross_distance hY hu hx hy
    · rw [dist_comm]
      exact cross_distance hY hu hy hx
    · rw [← mirror_dist hu c x y]
      exact hY.pair _ (show mirror u c x ∈ moving Y u c from hx).1 _
        (show mirror u c y ∈ moving Y u c from hy).1

variable [FiniteDimensional ℝ E] (m : Measure E) [m.IsAddHaarMeasure]

omit [BorelSpace E] in
theorem Body.finite (hY : Body b R Y) : m Y ≠ ∞ :=
  measure_ne_top_of_subset hY.bound (isCompact_closedBall (0:E) R).measure_lt_top.ne

/-- All the old outside mass in the patch contributes to the decrease.
No other points can move out of the target ball. -/
theorem polarize (hY : Body b R Y) (hu : ‖u‖ = 1) (hc : 0 ≤ c) (B : ℝ) :
    ∃ Z : Set E, Body b R Z ∧ m.real Z = m.real Y ∧
      m.real (Z \ closedBall 0 B) +
        m.real ((Y \ closedBall 0 B) ∩ patch b B u c) ≤ m.real (Y \ closedBall 0 B) := by
  have hf : MeasurePreserving (mirror u c) m m := reflection_preserves m u hu c
  refine ⟨_,polarized_body hY hu hc,?_⟩
  apply move_mass (mirror_twice hu c) hf (hY.finite m)
    (moving_measurable hY.meas u c) measurableSet_closedBall (fun x hx => hx.1)
  · apply disjoint_left.mpr
    intro x hx hy
    change mirror u c x ∈ moving Y u c at hy
    exact hy.2.2 (by rwa [mirror_twice hu c x])
  · intro x hx h
    exact mem_closedBall_zero_iff.mpr ((mirror_norm hu hc hx.2.1).trans
      (mem_closedBall_zero_iff.mp h))
  · intro x hx hp
    exact ⟨⟨hx,hp.1,fun hy => hp.2.1.not_ge (hY.pair x hx _ hy)⟩,
      mem_closedBall_zero_iff.mpr hp.2.2.le⟩

end BorsukParity.Isodiametric
