module

public import BorsukParity.IsodiametricCover
public import BorsukParity.IsodiametricPolarization

@[expose] public section

/-! The Euclidean isodiametric inequality. A shell of inner radius B>b
has a finite cover by patches, each with its own polarizing plane.
The cover argument bounds the volume by the ball of radius B. We then
let B decrease to b. -/

open MeasureTheory Metric Set Filter
open scoped Topology

namespace BorsukParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (m : Measure E) [m.IsAddHaarMeasure]

open Isodiametric

private theorem volume_enlarged {b B R : ℝ} {Y : Set E} (hY : Body b R Y)
    (hb : 0 < b) (hB : b < B) : m.real Y ≤ m.real (closedBall 0 B) := by
  let I := {p : E × ℝ // ‖p.1‖ = 1 ∧ 0 ≤ p.2}
  let U (i : I) := patch b B i.val.1 i.val.2
  have hs : IsCompact (closedBall (0:E) R \ ball 0 B) :=
    (isCompact_closedBall (0:E) R).diff isOpen_ball
  have hU : closedBall (0:E) R \ ball 0 B ⊆ ⋃ i, U i := by
    intro x hx
    have h : B ≤ ‖x‖ := le_of_not_gt fun h => hx.2 (mem_ball_zero_iff.mpr h)
    obtain ⟨u,c,hu,hc,hp⟩ := patch_exists hb hB h
    exact mem_iUnion.mpr ⟨⟨(u,c),hu,hc⟩,hp⟩
  obtain ⟨t,ht⟩ := hs.elim_finite_subcover U (fun i => patch_open _ _ _ _) hU
  apply volume_of_cover m (C := Body b R) hY (isCompact_closedBall (0:E) B).measure_lt_top.ne U t
  · intro X hX x hx
    exact ht ⟨hX.bound hx.1,fun h => hx.2 (ball_subset_closedBall h)⟩
  · intro X hX i
    exact polarize m hX i.property.1 i.property.2 B

/-- In a finite-dimensional real inner product space every compact set of
diameter at most 2b has at most the Haar measure of the closed b-ball. -/
theorem euclidean_isodiametric : Isodiametric m := by
  intro Y hy b hb hd
  obtain ⟨R,hR⟩ := hy.isBounded.subset_closedBall 0
  have hY : Body b R Y := ⟨hy.measurableSet,hR,fun x hx y hy' =>
    (dist_le_diam_of_mem hy.isBounded hx hy').trans hd⟩
  rw [Measure.addHaar_real_closedBall' m 0 hb.le]
  let f (r : ℝ) := r^Module.finrank ℝ E * m.real (closedBall 0 1)
  have hc : Continuous f := by unfold f; fun_prop
  apply ge_of_tendsto (show Tendsto f (𝓝[>] b) (𝓝 (f b)) from
    hc.continuousAt.continuousWithinAt)
  filter_upwards [self_mem_nhdsWithin] with B hB
  have h : b < B := hB
  simpa only [Measure.addHaar_real_closedBall' m 0 (hb.trans h).le] using
    volume_enlarged m hY hb h

end BorsukParity
