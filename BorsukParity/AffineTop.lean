module

public import BorsukParity.ProjectionLowRank
public import BorsukParity.AffineLoss

@[expose] public section

/-! The top singular subspace of an arbitrary linear map on the centered
projectors. At equality in the diameter estimate the affine image and
projection to this subspace have identical multiple-cover counts. This
reduces the upper bound to the cases with top multiplicity at least three. -/

open Set Metric InnerProductSpace BorsukFormal

namespace BorsukParity.ProjectorModel

variable {V E G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ E]
  {p : V → E} {T : E →ₗ[ℝ] G} {D : ℝ} {s n : ℕ}

/-- The top singular subspace of a nonzero map, defined by normalizing
its restriction to the finite-dimensional range. -/
noncomputable def topSpace (T : E →ₗ[ℝ] G) :=
  equalitySpace (‖T.toContinuousLinearMap‖⁻¹ • T.rangeRestrict.toContinuousLinearMap)

theorem mem_topSpace (hT : 0 < ‖T.toContinuousLinearMap‖) (x : E) :
    x ∈ topSpace T ↔ ‖T x‖ = ‖T.toContinuousLinearMap‖ * ‖x‖ := by
  let S := ‖T.toContinuousLinearMap‖⁻¹ • T.rangeRestrict.toContinuousLinearMap
  have he (y : E) : ‖S y‖ = ‖T.toContinuousLinearMap‖⁻¹ * ‖T y‖ := by
    unfold S
    rw [smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    rfl
  have hs : ‖S‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    rw [he, one_mul, inv_mul_le_iff₀ hT]
    exact T.toContinuousLinearMap.le_opNorm y
  rw [topSpace, mem_equalitySpace_iff hs, he, inv_mul_eq_iff_eq_mul₀ hT.ne']

theorem topSpace_rank (hT : 0 < ‖T.toContinuousLinearMap‖) :
    Module.finrank ℝ (topSpace T) ≤ Module.finrank ℝ (LinearMap.range T) := by
  apply LinearMap.finrank_le_finrank_of_injective (f := T.rangeRestrict.comp (topSpace T).subtype)
  intro x y he
  apply Subtype.ext
  change T.rangeRestrict (x:E) = T.rangeRestrict (y:E) at he
  have hz := (mem_topSpace hT _).mp ((topSpace T).sub_mem x.property y.property)
  have he' : T x = T y := congrArg Subtype.val he
  rw [map_sub, he', sub_self, norm_zero] at hz
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_left hT.ne'))

private theorem top_pair (hT : 0 < ‖T.toContinuousLinearMap‖) (b : G) {x y : E}
    (hxy : dist x y ≤ D) :
    dist (T x + b) (T y + b) = D * ‖T.toContinuousLinearMap‖ ↔
    dist ((topSpace T).starProjection x) ((topSpace T).starProjection y) = D := by
  rw [dist_add_right, dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, mul_comm D]
  rw [dist_eq_norm] at hxy
  have hle : ‖T (x-y)‖ ≤ ‖T.toContinuousLinearMap‖ * ‖x-y‖ :=
    T.toContinuousLinearMap.le_opNorm _
  have hp := (topSpace T).norm_starProjection_apply_le (x-y)
  have hm := (mem_topSpace hT (x-y)).symm.trans ((topSpace T).mem_iff_norm_starProjection _)
  constructor
  · intro he
    have h := le_antisymm hxy (le_of_mul_le_mul_left (he.symm.trans_le hle) hT)
    exact (hm.mp (by rw [h, he])).trans h
  · intro he
    have h := le_antisymm hxy (he.symm.trans_le hp)
    exact (hm.mpr (he.trans h.symm)).trans (by rw [h])

theorem diam_affine_le (h : ProjectorModel p) (T : E →ₗ[ℝ] G) :
    diam (T '' (p '' sphere (0 : V) 1)) ≤ Real.sqrt 2 * ‖T.toContinuousLinearMap‖ := by
  apply diam_le_of_forall_dist_le (by positivity)
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [dist_eq_norm, ← map_sub, mul_comm]
  apply (T.toContinuousLinearMap.le_opNorm (x-y)).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← dist_eq_norm]
  exact (dist_le_diam_of_mem h.compact.isBounded hx hy).trans
    (Real.le_sqrt_of_sq_le h.diam_sq.le)

/-- At equality, diameter pairs are preserved by top-space projection,
and both images have the same thresholds for every multiplicity. -/
theorem affine_top_iff (h : ProjectorModel p) (b : G) (hD : 0 < D)
    (hd : diam (T '' (p '' sphere (0 : V) 1)) = D)
    (he : D = Real.sqrt 2 * ‖T.toContinuousLinearMap‖) :
    diam ((topSpace T).starProjection '' (p '' sphere (0 : V) 1)) =
      diam (p '' sphere (0 : V) 1) ∧
    ∀ s n, StrictMultiCover ((fun z => T z + b) '' (p '' sphere (0 : V) 1)) s n ↔
      StrictMultiCover ((topSpace T).starProjection '' (p '' sphere (0 : V) 1)) s n := by
  let C := p '' sphere (0 : V) 1
  let g := fun z => T z + b
  let W := topSpace T
  have ht : 0 < ‖T.toContinuousLinearMap‖ :=
    pos_of_mul_pos_right (hD.trans_eq he) (Real.sqrt_nonneg _)
  have hp : diam C = Real.sqrt 2 := by
    rw [← h.diam_sq, Real.sqrt_sq diam_nonneg]
  have hg : Continuous g := T.continuous_of_finiteDimensional.add continuous_const
  have hgd : diam (g '' C) = D := by
    have hi : Isometry (fun z : G => z + b) := Isometry.of_dist_eq fun z w => dist_add_right _ _ _
    simpa only [Set.image_image,g] using (hi.diam_image (T '' C)).trans hd
  have hpair (x : E) (hx : x ∈ C) (y : E) (hy : y ∈ C) :
      dist (g x) (g y) = diam (g '' C) ↔
      dist (W.starProjection x) (W.starProjection y) = diam C := by
    rw [hgd,he,← hp]
    exact top_pair ht b (dist_le_diam_of_mem h.compact.isBounded hx hy)
  have hw : diam (W.starProjection '' C) = diam C := by
    apply le_antisymm
    · apply diam_le_of_forall_dist_le diam_nonneg
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      rw [dist_eq_norm, ← map_sub]
      exact (W.norm_starProjection_apply_le _).trans
        ((dist_eq_norm x y).symm.trans_le (dist_le_diam_of_mem h.compact.isBounded hx hy))
    have hn : (g '' C).Nonempty := by
      by_contra! he'
      rw [he',diam_empty] at hgd
      exact hD.ne hgd
    obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,hxy⟩ :=
      exists_dist_eq_diam_of_isCompact (h.compact.image hg) hn
    exact ((hpair x hx y hy).mp hxy).symm.trans_le
      (dist_le_diam_of_mem (h.compact.image W.starProjection.continuous).isBounded
        (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))
  refine ⟨hw,?_⟩
  intro s n
  constructor
  · intro hcov
    apply hcov.transfer h.compact hg W.starProjection.continuous
      (by rw [hw,hp]; positivity)
    intro x hx y hy hxy
    exact (hpair x hx y hy).mpr (hxy.trans hw)
  · intro hcov
    apply hcov.transfer h.compact W.starProjection.continuous hg (hD.trans_eq hgd.symm)
    intro x hx y hy hxy
    exact ((hpair x hx y hy).mp hxy).trans hw.symm

/-- The dimension plus one theorem is unconditional when the largest
singular value has multiplicity one or two. -/
theorem affine_top_low (h : ProjectorModel p) (b : G) (hD : 0 < D)
    (hd : diam (T '' (p '' sphere (0 : V) 1)) = D)
    (hk : Module.finrank ℝ (topSpace T) ≤ 2) :
    StrictPartition ((fun z => T z + b) '' (p '' sphere (0 : V) 1))
      (Module.finrank ℝ (vectorSpan ℝ ((fun z => T z + b) '' (p '' sphere (0 : V) 1))) + 1) := by
  rcases (hd.symm.trans_le (h.diam_affine_le T)).lt_or_eq with hlt | he
  · exact h.affine_loss_partition b hD hd hlt
  let W := topSpace T
  let C := p '' sphere (0 : V) 1
  obtain ⟨hw,hcov⟩ := h.affine_top_iff b hD hd he
  change diam (W.starProjection '' C) = diam C at hw
  have ht : 0 < ‖T.toContinuousLinearMap‖ :=
    pos_of_mul_pos_right (hD.trans_eq he) (Real.sqrt_nonneg _)
  have hp : 0 < diam (W.starProjection '' C) := by
    rw [hw]
    nlinarith [h.diam_sq, diam_nonneg (s := p '' sphere (0 : V) 1)]
  have hk' : Module.finrank ℝ W ≠ 0 := by
    intro hz
    have h0 := Submodule.finrank_eq_zero.mp hz
    have hh : (W.starProjection '' C).Subsingleton := by
      rw [← vectorSpan_eq_bot_iff_subsingleton ℝ, h.projection_span, h0]
    exact hp.ne (diam_subsingleton hh).symm
  have hπ : StrictPartition (W.starProjection '' C) (Module.finrank ℝ W + 1) := by
    change Module.finrank ℝ W ≤ 2 at hk
    rcases (show Module.finrank ℝ W = 1 ∨ Module.finrank ℝ W = 2 by omega) with h1|h2
    · rw [h1]
      exact h.line_projection h1
    · rw [h2]
      exact h.plane_projection h2
  have hg : Continuous (fun z => T z + b) := T.continuous_of_finiteDimensional.add continuous_const
  rw [h.vectorSpan_image, ← strictMultiCover_one_iff (h.compact.image hg).isBounded, hcov]
  have hm := (strictMultiCover_one_iff
    (h.compact.image W.starProjection.continuous).isBounded).mpr hπ
  exact CoverBelow.pad hm hp (Nat.add_le_add_right (topSpace_rank ht) 1)

/-- Every positive-dimensional affine image of rank at most two
therefore satisfies the intrinsic dimension bound. -/
theorem affine_low (h : ProjectorModel p) (b : G)
    (hp : 0 < Module.finrank ℝ (LinearMap.range T))
    (hk : Module.finrank ℝ (LinearMap.range T) ≤ 2) :
    StrictPartition ((fun z => T z + b) '' (p '' sphere (0 : V) 1))
      (Module.finrank ℝ (LinearMap.range T) + 1) := by
  let C := p '' sphere (0 : V) 1
  have hn : (T '' C).Nontrivial := by
    by_contra he
    have hz := (vectorSpan_eq_bot_iff_subsingleton ℝ).mpr (Set.not_nontrivial_iff.mp he)
    have heq : vectorSpan ℝ (T '' C) = LinearMap.range T := by
      simpa only [add_zero,C] using h.vectorSpan_image T 0
    rw [heq] at hz
    rw [hz] at hp
    simp at hp
  have hD := Metric.diam_pos hn (h.compact.image T.continuous_of_finiteDimensional).isBounded
  have ht := pos_of_mul_pos_right (hD.trans_le (h.diam_affine_le T)) (Real.sqrt_nonneg _)
  have hh := h.affine_top_low b hD rfl ((topSpace_rank ht).trans hk)
  rw [h.vectorSpan_image] at hh
  exact hh

end BorsukParity.ProjectorModel
