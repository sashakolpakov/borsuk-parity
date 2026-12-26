module

public import BorsukParity.BalancedRank

@[expose] public section

/-! The additional six-piece estimate in §25. The same argument gives
2s + 4 pieces for s-fold covers. Outside the branch set there is at most
one neighbor, and the possible neighbors have four real parameters. -/

open Set Metric InnerProductSpace BorsukFormal
open scoped InnerProductSpace NNReal

namespace BorsukParity.ProjectorModel

variable {V E G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] {p : V → E} {s n : ℕ} {D : ℝ}

omit [InnerProductSpace ℝ G] in
/-- At a budget of 2s + 4, the extension from the branch set is
independent of the dimension of the target. -/
theorem extend_from_branch (h : ProjectorModel p) {g : E → G} {K : ℝ≥0}
    (hg : LipschitzWith K g) (hD : 0 < D) (hd : diam (g '' (p '' sphere (0 : V) 1)) ≤ D)
    (hs : 1 ≤ s) (hn : 2*s+4 ≤ n)
    (hb : CoverBelow (branchSet (g '' (p '' sphere (0 : V) 1)) D) D s n) :
    CoverBelow (g '' (p '' sphere (0 : V) 1)) D s n := by
  let X := g '' (p '' sphere (0 : V) 1)
  have hc : IsCompact X := h.compact.image hg.continuous
  have h1 (k : ℕ) (hk : (neighborTuples X (branchSet X D) D k).Nonempty) : k ≤ 1 := by
    obtain ⟨y,hy,x,hx,hnx,he⟩ := hk
    by_contra! h2
    let i : Fin k := ⟨0,by omega⟩
    let j : Fin k := ⟨1,by omega⟩
    have hij : i ≠ j := by simp [i,j]
    exact hnx (subset_closure ⟨hx,y i,(he i).1,y j,(he j).1,(he i).2,(he j).2,
      hy.ne hij⟩)
  refine coverBelow_strata hc hD hd isClosed_closure
    (fun _ hx => (branchSet_subset_endpoints hc D hx).1) hs (by omega) hb h1 (fun _ => 4) ?_ ?_
  · intro k hk hne
    have : k = 1 := by have := h1 _ hne; omega
    subst k
    apply h.singleton_parameters hg
    rintro y ⟨_,x,_,_,hy⟩
    exact (hy 0).1
  · intro k hk hne
    have : k = 1 := by have := h1 _ hne; omega
    rw [this]
    exact hn

variable [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] G}

theorem loss_six_cover [FiniteDimensional ℝ G] (h : ProjectorModel p) (hD : 0 < D)
    (hd : diam (T '' (p '' sphere (0 : V) 1)) = D)
    (hloss : ∃ v : E, (D^2/2) * ‖v‖ ^ 2 < ‖T v‖ ^ 2) (hs : 1 ≤ s) :
    StrictMultiCover (T '' (p '' sphere (0 : V) 1)) s (2*s + 4) := by
  let C := p '' sphere (0 : V) 1
  have hscale : (D^2/2) * diam C ^ 2 = D ^ 2 := by unfold C; rw [h.diam_sq]; ring
  have hP := h.projector_pairs hD hd
  have hp : 0 < diam C := by
    unfold C
    nlinarith [h.diam_sq, diam_nonneg (s := p '' sphere (0 : V) 1)]
  have hbal := h.balanced_kernel hP hloss
  have hπ := balanced_cover h.compact hp hbal hs
  rw [← coverBelow_diam, hd]
  apply h.extend_from_branch (g := T) T.toContinuousLinearMap.lipschitzWith hD hd.le hs le_rfl
  apply (hP.transfer h.compact hD hd hscale hπ).pad hD
  have := h.balanced_rank hbal
  omega

/-- The strict-loss bound in arbitrary target dimension. -/
theorem affine_loss_six_cover (h : ProjectorModel p) (b : G) (hD : 0 < D)
    (hd : diam (T '' (p '' sphere (0 : V) 1)) = D)
    (hloss : D < Real.sqrt 2 * ‖T.toContinuousLinearMap‖) (hs : 1 ≤ s) :
    StrictMultiCover ((fun z => T z + b) '' (p '' sphere (0 : V) 1)) s
      (2*s + 4) := by
  let C := p '' sphere (0 : V) 1
  let R := T.rangeRestrict
  have hR : diam (R '' C) = D := by
    have hi : Isometry (Subtype.val : LinearMap.range T → G) := isometry_subtype_coe
    rw [← hi.diam_image, Set.image_image]
    exact hd
  have hneg : ∃ v : E, (D^2/2) * ‖v‖ ^ 2 < ‖R v‖ ^ 2 := negative_defect hD hloss
  have hcov := h.loss_six_cover hD hR hneg hs
  have hg : Continuous (fun z => T z + b) := T.continuous_of_finiteDimensional.add continuous_const
  have he : diam ((fun z => T z + b) '' C) = D := by
    have hi : Isometry (fun z : G => z + b) := Isometry.of_dist_eq fun z w => dist_add_right _ _ _
    simpa only [Set.image_image] using (hi.diam_image (T '' C)).trans hd
  apply hcov.transfer h.compact R.continuous_of_finiteDimensional hg (hD.trans_eq he.symm)
  intro z _ w _ hzw
  rw [dist_add_right] at hzw
  exact hzw.trans (he.trans hR.symm)

/-- The extra six-piece conclusion of the affine theorem in §25. -/
theorem affine_loss_six_partition (h : ProjectorModel p) (b : G) (hD : 0 < D)
    (hd : diam (T '' (p '' sphere (0 : V) 1)) = D)
    (hloss : D < Real.sqrt 2 * ‖T.toContinuousLinearMap‖) :
    StrictPartition ((fun z => T z + b) '' (p '' sphere (0 : V) 1))
      6 := by
  have hg : Continuous (fun z => T z + b) := T.continuous_of_finiteDimensional.add continuous_const
  rw [← strictMultiCover_one_iff (h.compact.image hg).isBounded]
  exact h.affine_loss_six_cover b hD hd hloss (s := 1) le_rfl

end BorsukParity.ProjectorModel
