module

public import BorsukParity.ProjectionDiameter

@[expose] public section

/-! The strict diameter-loss case of §25. A direction of negative defect
allows us to join any two opposite kernel vectors through negative defect.
The support imbalance must vanish somewhere on this path. Since a nonzero
balanced direction is parallel to a source chord, the zero can occur only
at an endpoint. Thus every direction in the kernel is balanced. -/

open Set Metric InnerProductSpace BorsukFormal
open scoped InnerProductSpace

namespace BorsukParity.ProjectorModel

variable {V E G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ E] {C : Set E} {p : V → E} {T : E →ₗ[ℝ] G}
  {D : ℝ} {s : ℕ}

/-- A compact set contained in the ball of radius D/2 has only antipodal
pairs at distance D, and its branch set at threshold D is empty. -/
theorem half_ball_cover (hc : IsCompact C) (hD : 0 < D)
    (hr : ∀ x ∈ C, ‖x‖ ≤ D / 2) (hs : 1 ≤ s) :
    CoverBelow C D s (2*s + Module.finrank ℝ E - 1) := by
  have hd : diam C ≤ D := by
    apply diam_le_of_forall_dist_le hD.le
    intro x hx y hy
    rw [dist_eq_norm]
    linarith [norm_sub_le x y, hr x hx, hr y hy]
  have ha (x : E) (hx : x ∈ C) (y : E) (hy : y ∈ C) (hxy : dist x y = D) : y = -x := by
    have hd' : ‖x-y‖ ^ 2 = D ^ 2 := by rw [← dist_eq_norm, hxy]
    rw [norm_sub_sq_real] at hd'
    have he : ‖x+y‖ ^ 2 = 0 := by
      have h0 := sq_nonneg ‖x+y‖
      rw [norm_add_sq_real] at h0 ⊢
      linarith [pow_le_pow_left₀ (norm_nonneg _) (hr x hx) 2,
        pow_le_pow_left₀ (norm_nonneg _) (hr y hy) 2]
    exact eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (sq_eq_zero_iff.mp he))
  have hb : branchSet C D = ∅ := by
    unfold branchSet
    rw [← closure_empty (X := E)]
    congr 1
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨hx,y,hy,z,hz,hxy,hxz,hne⟩
    exact hne ((ha x hx y hy hxy).trans (ha x hx z hz hxz).symm)
  apply (coverBelow_branch_iff rfl hc hD hd hs le_rfl).mpr
  rw [hb]
  exact ⟨fun _ => ∅, fun _ => ⟨Subset.rfl, by rwa [diam_empty]⟩, fun _ hx => False.elim hx⟩

/-- Balanced support in all retained directions places the orthogonal
image in the half-diameter ball. -/
theorem balanced_radius (hc : IsCompact C) {W : Submodule ℝ E}
    (hb : ∀ u ∈ W, BalancedScore C u) {x : E} (hx : x ∈ C) :
    ‖W.starProjection x‖ ≤ diam C / 2 := by
  let u := W.starProjection x
  have hu : u ∈ W := (W.orthogonalProjectionOnto x).property
  have he := W.starProjection_inner_eq_zero x u hu
  rw [inner_sub_left, real_inner_comm u x, sub_eq_zero] at he
  change ⟪u,x⟫_ℝ = ⟪u,u⟫_ℝ at he
  rw [real_inner_self_eq_norm_sq] at he
  obtain ⟨y,hy,z,hz,hs,hmax⟩ := hb _ hu
  have hi := (real_inner_le_norm u (y-z)).trans
    (mul_le_mul_of_nonneg_left ((dist_eq_norm y z).symm.trans_le
      (dist_le_diam_of_mem hc.isBounded hy hz)) (norm_nonneg u))
  rw [inner_sub_right] at hi
  change ‖u‖ ≤ _
  by_cases hn : u = 0
  · rw [hn,norm_zero]
    exact div_nonneg diam_nonneg (by norm_num)
  exact le_of_mul_le_mul_left (by linarith [(hmax x hx).2]) (norm_pos_iff.mpr hn)

/-- In particular, all balanced projections have the full collection
of multiple-cover bounds, including the dimension plus one bound. -/
theorem balanced_cover (hc : IsCompact C) (hD : 0 < diam C)
    {W : Submodule ℝ E} (hb : ∀ u ∈ W, BalancedScore C u) (hs : 1 ≤ s) :
    CoverBelow (W.starProjection '' C) (diam C) s (2*s + Module.finrank ℝ W - 1) := by
  let Y := W.orthogonalProjectionOnto '' C
  have hyr : ∀ y ∈ Y, ‖y‖ ≤ diam C / 2 := by
    rintro _ ⟨x,hx,rfl⟩
    exact balanced_radius hc hb hx
  obtain ⟨A, hA, ha⟩ := half_ball_cover (hc.image W.orthogonalProjectionOnto.continuous) hD hyr hs
  have hi : Isometry (Subtype.val : W → E) := isometry_subtype_coe
  have he : W.starProjection '' C = Subtype.val '' Y := by unfold Y; rw [Set.image_image]; rfl
  rw [he]
  refine ⟨fun i => Subtype.val '' A i, fun i => ⟨image_mono (hA i).1,
    (hi.diam_image _).trans_lt (hA i).2⟩, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨e, he⟩ := ha x hx
  exact ⟨e, fun i => ⟨x,he i,rfl⟩⟩

section Defect

variable [FiniteDimensional ℝ G] {δ : ℝ}

/-- A strictly negative value of the defect forces balance on its kernel. -/
theorem balanced_kernel (h : ProjectorModel p)
    (hP : ProjectorPairs (p '' sphere (0 : V) 1) T δ D)
    (hloss : ∃ v : E, δ * ‖v‖ ^ 2 < ‖T v‖ ^ 2) :
    ∀ u ∈ LinearMap.ker (projectorDefect T δ), BalancedScore (p '' sphere (0 : V) 1) u := by
  let A := projectorDefect T δ
  have he (x y : E) : ⟪A x, y⟫_ℝ = δ * ⟪x,y⟫_ℝ - ⟪T x,T y⟫_ℝ := by
    change ⟪δ • x - LinearMap.adjoint T (T x), y⟫_ℝ = _
    rw [inner_sub_left, real_inner_smul_left, LinearMap.adjoint_inner_left]
  obtain ⟨v, hv⟩ := hloss
  have hv' : ⟪A v,v⟫_ℝ < 0 := by
    rw [he, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact sub_neg.mpr hv
  obtain ⟨F, hf, hodd, hb⟩ := h.imbalance
  intro u hu
  change A u = 0 at hu
  have hvu : ⟪A v,u⟫_ℝ = 0 := by
    rw [he, real_inner_comm u v, real_inner_comm (T u) (T v), ← he, hu, inner_zero_left]
  let w (t : ℝ) := t • u + (1 - t^2) • v
  have hw : Continuous w := by unfold w; fun_prop
  have hlo : w (-1) = -u := by norm_num [w]
  have hhi : w 1 = u := by norm_num [w]
  have hz : ∃ t ∈ Icc (-1 : ℝ) 1, F (w t) = 0 := by
    have hm : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
    have hp : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
    have hc : Continuous (fun t => F (w t)) := hf.comp hw
    rcases le_total (F u) 0 with h0 | h0
    · exact isPreconnected_Icc.intermediate_value₂ hp hm hc.continuousOn continuousOn_const
        (by simpa [hhi] using h0) (by simpa [hlo, hodd] using h0)
    · exact isPreconnected_Icc.intermediate_value₂ hm hp hc.continuousOn continuousOn_const
        (by simpa [hlo, hodd] using h0) (by simpa [hhi] using h0)
  obtain ⟨t, _, ht⟩ := hz
  by_cases ht' : 1 - t^2 = 0
  · rcases (sq_eq_one_iff.mp (by linarith : t^2 = 1)) with rfl | rfl
    · exact hb u (by simpa [hhi] using ht)
    · exact hb u (by simpa [hlo,hodd] using ht)
  have hneg : ⟪A (w t), w t⟫_ℝ < 0 := by
    unfold w
    rw [map_add, map_smul, hu, smul_zero, zero_add, map_smul, real_inner_smul_left,
      inner_add_right, real_inner_smul_right, hvu, mul_zero, zero_add,
      real_inner_smul_right, ← mul_assoc, ← pow_two]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ht') hv'
  have hn : w t ≠ 0 := by
    intro h0
    simp [h0] at hneg
  obtain ⟨x,hx,y,hy,_,a,ha⟩ := h.balanced_chord hn (hb _ ht)
  rw [ha, map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two] at hneg
  exact False.elim (hneg.not_ge (mul_nonneg (sq_nonneg _) (hP.differences x hx y hy)))

/-- The spectral and sign assumptions needed for the branch-kernel
argument hold for each positive-diameter image. -/
theorem projector_pairs (h : ProjectorModel p) (hD : 0 < D)
    (hd : diam (T '' (p '' sphere (0 : V) 1)) = D) :
    ProjectorPairs (p '' sphere (0 : V) 1) T (D^2/2) D := by
  have hscale : (D^2/2) * diam (p '' sphere (0 : V) 1) ^ 2 = D ^ 2 := by rw [h.diam_sq]; ring
  refine ⟨by positivity, ?_, defect_nonneg_of_parallel h.compact hd hscale ?_, ?_⟩
  · rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((h.norm_sq (by simpa using hz)).trans (h.norm_sq (by simpa using hw)).symm)
  · rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ _
    exact h.parallel (by simpa using hz) (by simpa using hw)
  · rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ he
    exact h.diameter_scalar (by simpa using hz) (by simpa using hw) hD hd he

/-- The branch-kernel reduction now gives the multiple-cover estimate
without a partition hypothesis on the orthogonal images. -/
theorem loss_cover (h : ProjectorModel p) (hD : 0 < D)
    (hd : diam (T '' (p '' sphere (0 : V) 1)) = D)
    (hloss : ∃ v : E, (D^2/2) * ‖v‖ ^ 2 < ‖T v‖ ^ 2) (hs : 1 ≤ s) :
    StrictMultiCover (T '' (p '' sphere (0 : V) 1)) s (2*s + Module.finrank ℝ G - 1) := by
  let C := p '' sphere (0 : V) 1
  have hscale : (D^2/2) * diam C ^ 2 = D ^ 2 := by unfold C; rw [h.diam_sq]; ring
  have hP := h.projector_pairs hD hd
  have hp : 0 < diam C := by
    unfold C
    nlinarith [h.diam_sq, diam_nonneg (s := p '' sphere (0 : V) 1)]
  have hπ := balanced_cover h.compact hp (h.balanced_kernel hP hloss) hs
  rw [← coverBelow_diam, hd]
  apply (coverBelow_branch_iff rfl (h.compact.image T.continuous_of_finiteDimensional)
    hD hd.le hs le_rfl).mpr
  exact (hP.transfer h.compact hD hd hscale hπ).pad hD
    (Nat.sub_le_sub_right (Nat.add_le_add_left (projector_kernel_finrank_le T hP.positive) _) _)

end Defect

/-- A strict inequality between the image diameter and the product of
operator norm and source diameter gives a direction of negative defect. -/
theorem negative_defect (hD : 0 < D)
    (hloss : D < Real.sqrt 2 * ‖T.toContinuousLinearMap‖) :
    ∃ v : E, (D^2/2) * ‖v‖ ^ 2 < ‖T v‖ ^ 2 := by
  by_contra! hn
  have hs : 0 < Real.sqrt 2 := by positivity
  have ht : ‖T.toContinuousLinearMap‖ ≤ D / Real.sqrt 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖T v‖ ≤ _
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact hn v
  exact hloss.not_ge (by rw [mul_comm]; exact (le_div_iff₀ hs).mp ht)

/-- Intrinsic dimension bound for affine images in arbitrary real inner
product spaces, in the strict diameter-loss regime. -/
theorem affine_loss_cover (h : ProjectorModel p) (b : G) (hD : 0 < D)
    (hd : diam (T '' (p '' sphere (0 : V) 1)) = D)
    (hloss : D < Real.sqrt 2 * ‖T.toContinuousLinearMap‖) (hs : 1 ≤ s) :
    StrictMultiCover ((fun z => T z + b) '' (p '' sphere (0 : V) 1)) s
      (2*s + Module.finrank ℝ (LinearMap.range T) - 1) := by
  let C := p '' sphere (0 : V) 1
  let R := T.rangeRestrict
  have hR : diam (R '' C) = D := by
    have hi : Isometry (Subtype.val : LinearMap.range T → G) := isometry_subtype_coe
    rw [← hi.diam_image, Set.image_image]
    exact hd
  have hneg : ∃ v : E, (D^2/2) * ‖v‖ ^ 2 < ‖R v‖ ^ 2 := negative_defect hD hloss
  have hcov := h.loss_cover hD hR hneg hs
  have hg : Continuous (fun z => T z + b) := T.continuous_of_finiteDimensional.add continuous_const
  have he : diam ((fun z => T z + b) '' C) = D := by
    have hi : Isometry (fun z : G => z + b) := Isometry.of_dist_eq fun z w => dist_add_right _ _ _
    simpa only [Set.image_image] using (hi.diam_image (T '' C)).trans hd
  apply hcov.transfer h.compact R.continuous_of_finiteDimensional hg (hD.trans_eq he.symm)
  intro z _ w _ hzw
  rw [dist_add_right] at hzw
  exact hzw.trans (he.trans hR.symm)

/-- The dimension plus one partition bound follows at multiplicity one. -/
theorem affine_loss_partition (h : ProjectorModel p) (b : G) (hD : 0 < D)
    (hd : diam (T '' (p '' sphere (0 : V) 1)) = D)
    (hloss : D < Real.sqrt 2 * ‖T.toContinuousLinearMap‖) :
    StrictPartition ((fun z => T z + b) '' (p '' sphere (0 : V) 1))
      (Module.finrank ℝ (vectorSpan ℝ ((fun z => T z + b) '' (p '' sphere (0 : V) 1))) + 1) := by
  have hg : Continuous (fun z => T z + b) := T.continuous_of_finiteDimensional.add continuous_const
  rw [h.vectorSpan_image, ← strictMultiCover_one_iff (h.compact.image hg).isBounded]
  convert h.affine_loss_cover b hD hd hloss (s := 1) le_rfl using 1
  omega

end BorsukParity.ProjectorModel
