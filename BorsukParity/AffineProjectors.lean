module

public import BorsukParity.Branching
public import BorsukParity.Contractions
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

/-! The branch-kernel reduction of §25. The source points represent
centered projectors P − I/3. We compare the norms of their centered image
lifts T(P − I/3), with the translation of the affine map removed. -/

open Set Metric BorsukFormal
open scoped InnerProductSpace

namespace BorsukParity

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

section Branch

omit [InnerProductSpace ℝ G] in
/-- A sign condition on all edges from points with two neighbors extends
to the closed branch set. At a limit point with just one neighbor it
suffices to retain the sign for some limiting edge. -/
theorem branch_norm_le {X : Set G} {D : ℝ} (hX : IsCompact X)
    (h : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, dist x y = D → dist x z = D → y ≠ z → ‖y‖ ≤ ‖x‖)
    {x y : G} (hx : x ∈ branchSet X D) (hy : y ∈ X) (he : dist x y = D) :
    ‖y‖ ≤ ‖x‖ := by
  let A := (X ×ˢ X) ∩ {p : G × G | dist p.1 p.2 = D ∧ ‖p.2‖ ≤ ‖p.1‖}
  have hc : IsCompact A := (hX.prod hX).inter_right
    ((isClosed_eq (continuous_fst.dist continuous_snd) continuous_const).inter
      (isClosed_le continuous_snd.norm continuous_fst.norm))
  have hsub : branchSet X D ⊆ Prod.fst '' A := by
    apply closure_minimal _ (hc.image continuous_fst).isClosed
    rintro x ⟨hx, y, hy, z, hz, hxy, hxz, hne⟩
    exact ⟨(x,y), ⟨⟨hx, hy⟩, hxy, h x hx y hy z hz hxy hxz hne⟩, rfl⟩
  obtain ⟨⟨u,z⟩, ⟨⟨hu,hz⟩, huz, hn⟩, rfl⟩ := hsub hx
  by_cases heq : y = z
  · subst y
    exact hn
  · exact h u hu y hy z hz he huz heq

end Branch

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
  {C : Set E} {T : E →ₗ[ℝ] G} {δ D : ℝ}

/-- The defect operator δI − T* T. Its quadratic form need only be
nonnegative on differences of source points. -/
noncomputable def projectorDefect (T : E →ₗ[ℝ] G) (δ : ℝ) : E →ₗ[ℝ] E :=
  δ • LinearMap.id - (LinearMap.adjoint T).comp T

private theorem defect_inner (T : E →ₗ[ℝ] G) (δ : ℝ) (x y : E) :
    ⟪projectorDefect T δ x, y⟫_ℝ = δ * ⟪x, y⟫_ℝ - ⟪T x, T y⟫_ℝ := by
  change ⟪δ • x - LinearMap.adjoint T (T x), y⟫_ℝ = _
  rw [inner_sub_left, real_inner_smul_left, LinearMap.adjoint_inner_left]

/-- The scalar controls the difference of squared norms in the centered
image. This identity avoids choosing a continuous scalar on image pairs. -/
theorem pair_scalar_norm {p q : E} {t : ℝ} (hn : ‖p‖ = ‖q‖)
    (ht : projectorDefect T δ (p - q) = t • (p + q)) :
    t * ‖p + q‖^2 = ‖T q‖^2 - ‖T p‖^2 := by
  have h := defect_inner T δ (p - q) (p + q)
  rw [ht, real_inner_smul_left, real_inner_self_eq_norm_sq, map_add, map_sub] at h
  simp only [inner_sub_left, inner_add_right, real_inner_self_eq_norm_sq] at h
  rw [real_inner_comm p q, real_inner_comm (T p) (T q), hn] at h
  linarith only [h]

private theorem pair_scalar_distance {p q : E} {t : ℝ} (hn : ‖p‖ = ‖q‖)
    (ht : projectorDefect T δ (p - q) = t • (p + q)) :
    δ * dist p q ^ 2 = dist (T p) (T q) ^ 2 := by
  have h := defect_inner T δ (p - q) (p - q)
  rw [ht, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm p q, hn, map_sub] at h
  rw [dist_eq_norm, dist_eq_norm]
  linarith only [h]

/-- Two distinct neighbors force a common nonpositive scalar. The
strictly positive cancellation factor is half the squared distance
between the two source neighbors. -/
theorem pair_scalar_nonpos {p q r : E} {t u : ℝ} (hδ : 0 < δ)
    (hq : ‖p‖ = ‖q‖) (hr : ‖p‖ = ‖r‖)
    (he : dist (T p) (T q) = dist (T p) (T r)) (hne : q ≠ r)
    (ht : projectorDefect T δ (p - q) = t • (p + q))
    (hu : projectorDefect T δ (p - r) = u • (p + r))
    (hpos : 0 ≤ ⟪projectorDefect T δ (q - r), q - r⟫_ℝ) :
    t = u ∧ t ≤ 0 := by
  have hdist : dist p q ^ 2 = dist p r ^ 2 :=
    mul_left_cancel₀ hδ.ne' ((pair_scalar_distance hq ht).trans
      ((congrArg (fun v : ℝ => v ^ 2) he).trans (pair_scalar_distance hr hu).symm))
  have eq₁ : 2 * ⟪p + q, p - r⟫_ℝ = dist q r ^ 2 := by
    simp only [dist_eq_norm, norm_sub_sq_real] at hdist ⊢
    simp only [inner_add_left, inner_sub_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm p q]
    linarith only [hdist, congrArg (fun v : ℝ => v^2) hq, congrArg (fun v : ℝ => v^2) hr]
  have eq₂ : 2 * ⟪p + r, p - q⟫_ℝ = dist q r ^ 2 := by
    simp only [dist_eq_norm, norm_sub_sq_real] at hdist ⊢
    simp only [inner_add_left, inner_sub_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm p r, real_inner_comm q r]
    linarith only [hdist, congrArg (fun v : ℝ => v^2) hq, congrArg (fun v : ℝ => v^2) hr]
  have hsym : ⟪projectorDefect T δ (p - q), p - r⟫_ℝ =
      ⟪projectorDefect T δ (p - r), p - q⟫_ℝ := by
    rw [defect_inner, defect_inner, real_inner_comm (p - q) (p - r),
      real_inner_comm (T (p - q)) (T (p - r))]
  rw [ht, hu, real_inner_smul_left, real_inner_smul_left] at hsym
  have hqr := pow_pos (dist_pos.mpr hne) 2
  have htu : t = u := by
    apply mul_right_cancel₀ hqr.ne'
    linarith only [hsym, congrArg (fun v : ℝ => t*v) eq₁, congrArg (fun v : ℝ => u*v) eq₂]
  subst u
  have hF : projectorDefect T δ (q - r) = t • (r - q) := by
    calc
      _ = projectorDefect T δ ((p - r) - (p - q)) := by rw [sub_sub_sub_cancel_left]
      _ = _ := by rw [map_sub, hu, ht, ← smul_sub, add_sub_add_left_eq_sub]
  rw [hF, real_inner_smul_left, ← neg_sub q r, inner_neg_left,
    real_inner_self_eq_norm_sq, ← dist_eq_norm] at hpos
  refine ⟨rfl, ?_⟩
  exact le_of_not_gt fun h => (mul_neg_of_pos_of_neg h (neg_neg_of_pos hqr)).not_ge hpos

/-- Algebraic inputs supplied by the spectral argument for centered
projectors. Each pair may choose its scalar independently. -/
structure ProjectorPairs (C : Set E) (T : E →ₗ[ℝ] G) (δ D : ℝ) : Prop where
  positive : 0 < δ
  spherical : ∀ p ∈ C, ∀ q ∈ C, ‖p‖ = ‖q‖
  differences : ∀ p ∈ C, ∀ q ∈ C, 0 ≤ ⟪projectorDefect T δ (p-q), p-q⟫_ℝ
  scalar : ∀ p ∈ C, ∀ q ∈ C, dist (T p) (T q) = D →
    ∃ t : ℝ, projectorDefect T δ (p-q) = t • (p+q)

/-- Every diameter pair in the closed branch set has source difference
in the kernel, for every choice of lifts. -/
theorem ProjectorPairs.branch_kernel (h : ProjectorPairs C T δ D) (hc : IsCompact C)
    {p q : E} (hp : p ∈ C) (hq : q ∈ C)
    (hb : T p ∈ branchSet (T '' C) D) (hb' : T q ∈ branchSet (T '' C) D)
    (hd : dist (T p) (T q) = D) :
    p - q ∈ LinearMap.ker (projectorDefect T δ) := by
  have norm_le : ∀ x ∈ T '' C, ∀ y ∈ T '' C, ∀ z ∈ T '' C,
      dist x y = D → dist x z = D → y ≠ z → ‖y‖ ≤ ‖x‖ := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ he he' hne
    obtain ⟨t, ht⟩ := h.scalar p hp q hq he
    obtain ⟨u, hu⟩ := h.scalar p hp r hr he'
    have hn := (pair_scalar_nonpos h.positive (h.spherical p hp q hq)
      (h.spherical p hp r hr) (he.trans he'.symm) (fun he => hne (congrArg T he))
      ht hu (h.differences q hq r hr)).2
    have hh := pair_scalar_norm (h.spherical p hp q hq) ht
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith only [hh, mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg ‖p + q‖)]
  have hX := hc.image T.continuous_of_finiteDimensional
  have heq := le_antisymm
    (branch_norm_le hX norm_le hb (mem_image_of_mem T hq) hd)
    (branch_norm_le hX norm_le hb' (mem_image_of_mem T hp) ((dist_comm _ _).trans hd))
  obtain ⟨t, ht⟩ := h.scalar p hp q hq hd
  have hz := pair_scalar_norm (h.spherical p hp q hq) ht
  rw [heq, sub_self] at hz
  rw [LinearMap.mem_ker, ht]
  rcases mul_eq_zero.mp hz with hzero | hzero
  · rw [hzero, zero_smul]
  · rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hzero), smul_zero]

/-- On the kernel of the defect operator the map T is injective. -/
theorem projector_kernel_finrank_le (T : E →ₗ[ℝ] G) (hδ : 0 < δ) :
    Module.finrank ℝ (LinearMap.ker (projectorDefect T δ)) ≤ Module.finrank ℝ G := by
  let K := LinearMap.ker (projectorDefect T δ)
  apply LinearMap.finrank_le_finrank_of_injective (f := T.comp K.subtype)
  intro x y he
  apply Subtype.ext
  change T (x : E) = T (y : E) at he
  have hz := K.sub_mem x.property y.property
  change δ • ((x : E) - y) - LinearMap.adjoint T (T ((x : E) - y)) = 0 at hz
  rw [map_sub, he, sub_self, map_zero, sub_zero] at hz
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hδ.ne')

/-- Compact projected classes can be pulled back and then pushed forward
on the closed branch set. This uses the original threshold D even if the
branch set has smaller diameter, and allows repeated labels. -/
theorem ProjectorPairs.transfer (h : ProjectorPairs C T δ D) (hc : IsCompact C)
    (hD : 0 < D) (hd : diam (T '' C) = D) (hscale : δ * diam C ^ 2 = D ^ 2)
    {s n : ℕ}
    (hcover : CoverBelow ((LinearMap.ker (projectorDefect T δ)).starProjection '' C)
      (diam C) s n) :
    CoverBelow (branchSet (T '' C) D) D s n := by
  let K := LinearMap.ker (projectorDefect T δ)
  let π := K.starProjection
  let H := branchSet (T '' C) D
  have hT := T.continuous_of_finiteDimensional
  have hX := hc.image hT
  have hH : IsCompact H := compact_branchSet hX D
  have hs : H ⊆ T '' C := fun _ hx => (branchSet_subset_endpoints hX D hx).1
  obtain ⟨A, hA, ha⟩ := hcover
  let L (i : Fin n) := (C ∩ T ⁻¹' H) ∩ π ⁻¹' closure (A i)
  have hL (i) : IsCompact (L i) :=
    (hc.inter_right (hH.isClosed.preimage hT)).inter_right
      (isClosed_closure.preimage π.continuous)
  refine ⟨fun i => T '' L i, fun i => ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.1.2
  · apply diam_lt_of_compact ((hL i).image hT) hD
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    apply ((dist_le_diam_of_mem hX.isBounded (hs hp.1.2) (hs hq.1.2)).trans_eq hd).lt_of_ne
    intro he
    have hk := h.branch_kernel hc hp.1.1 hq.1.1 hp.1.2 hq.1.2 he
    have hdist : dist (π p) (π q) = diam C := by
      rw [dist_eq_norm, ← map_sub, K.norm_starProjection_apply hk, ← dist_eq_norm]
      apply (sq_eq_sq₀ dist_nonneg diam_nonneg).mp
      apply mul_left_cancel₀ h.positive.ne'
      obtain ⟨t, ht⟩ := h.scalar p hp.1.1 q hq.1.1 he
      rw [pair_scalar_distance (h.spherical p hp.1.1 q hq.1.1) ht, he, hscale]
    have hb := ((hc.image π.continuous).isBounded.subset (hA i).1).closure
    have hle := dist_le_diam_of_mem hb (show π p ∈ closure (A i) from hp.2)
      (show π q ∈ closure (A i) from hq.2)
    rw [hdist, diam_closure] at hle
    exact (hA i).2.not_ge hle
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := hs hx
    obtain ⟨e, he⟩ := ha (π p) (mem_image_of_mem π hp)
    exact ⟨e, fun j => ⟨p, ⟨⟨hp, hx⟩, subset_closure (he j)⟩, rfl⟩⟩

/-- The d+1 conclusion of §25 from the spectral inputs and the strict
partition theorem of §24 for diameter-preserving orthogonal projections.
The normalization in the complex projective plane case is δ = D²/2. -/
theorem ProjectorPairs.partition (h : ProjectorPairs C T δ D) (hc : IsCompact C)
    (hD : 0 < D) (hd : diam (T '' C) = D) (hscale : δ * diam C ^ 2 = D ^ 2)
    (hproj : ∀ W : Submodule ℝ E, diam (W.starProjection '' C) = diam C →
      StrictPartition (W.starProjection '' C) (Module.finrank ℝ W + 1)) :
    StrictPartition (T '' C) (Module.finrank ℝ G + 1) := by
  let K := LinearMap.ker (projectorDefect T δ)
  have hX := hc.image T.continuous_of_finiteDimensional
  have hπ := hc.image K.starProjection.continuous
  have hle : diam (K.starProjection '' C) ≤ diam C := by
    apply diam_le_of_forall_dist_le diam_nonneg
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [dist_eq_norm, ← map_sub]
    exact (K.norm_starProjection_apply_le _).trans
      ((dist_eq_norm p q).symm.trans_le (dist_le_diam_of_mem hc.isBounded hp hq))
  have hp : CoverBelow (K.starProjection '' C) (diam C) 1 (Module.finrank ℝ K + 1) := by
    rcases hle.lt_or_eq with hl | he
    · exact ⟨fun _ => K.starProjection '' C, fun _ => ⟨Subset.rfl, hl⟩,
        fun _ hx => ⟨Fin.castLEEmb (by omega), fun _ => hx⟩⟩
    · rw [← he, coverBelow_diam, strictMultiCover_one_iff hπ.isBounded]
      exact hproj K he
  rw [← strictMultiCover_one_iff hX.isBounded, ← coverBelow_diam, hd]
  apply (coverBelow_branch_iff rfl hX hD hd.le le_rfl (by omega)).mpr
  exact (h.transfer hc hD hd hscale hp).pad hD
    (Nat.add_le_add_right (projector_kernel_finrank_le T h.positive) 1)

/-- For centered rank-one projectors, the spectral theorem expresses a
nonzero difference as a scalar multiple of an orthogonal-pair difference.
This suffices for positivity along all source differences. -/
theorem defect_nonneg_of_parallel (hc : IsCompact C) (hd : diam (T '' C) = D)
    (hscale : δ * diam C ^ 2 = D ^ 2)
    (hline : ∀ p ∈ C, ∀ q ∈ C, p ≠ q →
      ∃ u ∈ C, ∃ v ∈ C, dist u v = diam C ∧ ∃ r : ℝ, p - q = r • (u - v))
    (p : E) (hp : p ∈ C) (q : E) (hq : q ∈ C) :
    0 ≤ ⟪projectorDefect T δ (p-q), p-q⟫_ℝ := by
  by_cases he : p = q
  · simp [he]
  obtain ⟨u, hu, v, hv, huv, r, hr⟩ := hline p hp q hq he
  have hle := (dist_le_diam_of_mem (hc.image T.continuous_of_finiteDimensional).isBounded
    (mem_image_of_mem T hu) (mem_image_of_mem T hv)).trans_eq hd
  have hpos : 0 ≤ ⟪projectorDefect T δ (u-v), u-v⟫_ℝ := by
    rw [defect_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      map_sub, ← dist_eq_norm, ← dist_eq_norm, huv, hscale]
    exact sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg hle 2)
  rw [hr, map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two]
  exact mul_nonneg (sq_nonneg _) hpos

/-- The affine d+1 conclusion at the normalization of §25. The remaining
inputs are the geometry of the centered source, the spectral scalar identity
for lifted diameter pairs, and the projection bound of §24. No continuity
or compatibility of the scalars chosen on distinct pairs is assumed. -/
theorem affine_projector_partition (b : G) (hc : IsCompact C) (hsize : diam C ^ 2 = 2)
    (hsph : ∀ p ∈ C, ∀ q ∈ C, ‖p‖ = ‖q‖)
    (hD : 0 < D) (hd : diam (T '' C) = D)
    (hline : ∀ p ∈ C, ∀ q ∈ C, p ≠ q →
      ∃ u ∈ C, ∃ v ∈ C, dist u v = diam C ∧ ∃ r : ℝ, p - q = r • (u - v))
    (hscalar : ∀ p ∈ C, ∀ q ∈ C, dist (T p) (T q) = D →
      ∃ t : ℝ, projectorDefect T (D^2/2) (p-q) = t • (p+q))
    (hproj : ∀ W : Submodule ℝ E, diam (W.starProjection '' C) = diam C →
      StrictPartition (W.starProjection '' C) (Module.finrank ℝ W + 1)) :
    StrictPartition ((fun p => T p + b) '' C) (Module.finrank ℝ G + 1) := by
  have hscale : (D^2/2) * diam C ^ 2 = D ^ 2 := by rw [hsize]; ring
  have h : ProjectorPairs C T (D^2/2) D :=
    ⟨by positivity, hsph, defect_nonneg_of_parallel hc hd hscale hline, hscalar⟩
  have hT := T.continuous_of_finiteDimensional
  have hcov := (strictMultiCover_one_iff (hc.image hT).isBounded).mpr
    (h.partition hc hD hd hscale hproj)
  let g : G → G := fun x => x + b
  have hg : Isometry g := Isometry.of_dist_eq fun x y => by
    simp only [g, dist_eq_norm, add_sub_add_right_eq_sub]
  have he : diam ((fun p => T p + b) '' C) = diam (T '' C) := by
    simpa only [image_image, g] using hg.diam_image (T '' C)
  have ht : Continuous (fun p => T p + b) := hT.add continuous_const
  rw [← strictMultiCover_one_iff (hc.image ht).isBounded]
  apply hcov.transfer hc hT ht (hD.trans_eq (he.trans hd).symm)
  intro p _ q _ hpq
  exact (hg.dist_eq (T p) (T q)).symm.trans (hpq.trans he)

end BorsukParity
