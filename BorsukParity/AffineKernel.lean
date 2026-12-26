module

public import BorsukParity.AffineSix
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

/-! The kernel upper bound for strict diameter loss in §26. We work on
the compact space of oriented diameter pairs. This lets us use the
difference of the squared endpoint norms as a continuous signed coordinate
without having to choose a neighbor continuously. -/

open Set Metric BorsukFormal
open scoped InnerProductSpace

namespace BorsukParity.ProjectorModel

variable {E G H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {C : Set E} {D : ℝ} {s : ℕ}

section Transfer

omit [InnerProductSpace ℝ G] in
/-- Normalize a nonzero map that sends adjacent lifts to opposite vectors.
Only the diameter endpoints need to have lifts. -/
private theorem antipodal_cover [FiniteDimensional ℝ H] {Y : Set G}
    {U : Type*} [TopologicalSpace U] [CompactSpace U] (hc : IsCompact Y)
    (hD : 0 < D) (hd : diam Y = D) (g : U → G) (hg : Continuous g)
    (hm : ∀ z, g z ∈ Y)
    (hend : ∀ x ∈ Y, ∀ y ∈ Y, dist x y = D → ∃ z, g z = x)
    (f : U → H) (hf : Continuous f) (hne : ∀ z, f z ≠ 0)
    (hopp : ∀ z w, dist (g z) (g w) = D → f z = -f w) (hs : 1 ≤ s) :
    StrictMultiCover Y s (2*s + Module.finrank ℝ H - 1) := by
  let u (z : U) := ‖f z‖⁻¹ • f z
  have hu : Continuous u := (hf.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (hne z))).smul hf
  have hun (z : U) : ‖u z‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne z))]
  have hpair (z w : U) (hz : dist (g z) (g w) = D) : dist (u z) (u w) = 2 := by
    have hneg : u z = -u w := by simp [u,hopp z w hz]
    rw [dist_comm,hneg,dist_eq_norm,sub_neg_eq_add,← two_smul ℝ,norm_smul,hun,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),mul_one]
  have hsub : g '' univ ⊆ Y := by rintro _ ⟨z,_,rfl⟩; exact hm z
  have hY : Y.Nonempty := by
    by_contra! he
    rw [he,diam_empty] at hd
    exact hD.ne hd
  obtain ⟨x,hx,y,hy,hxy⟩ := exists_dist_eq_diam_of_isCompact hc hY
  have he := hxy.trans hd
  obtain ⟨z,rfl⟩ := hend x hx y hy he
  obtain ⟨w,rfl⟩ := hend y hy _ hx ((dist_comm _ _).trans he)
  have hgd : diam (g '' univ) = diam Y := by
    refine le_antisymm (diam_mono hsub hc.isBounded) (hxy.symm.trans_le ?_)
    exact dist_le_diam_of_mem (hc.isBounded.subset hsub)
      (mem_image_of_mem g (mem_univ z)) (mem_image_of_mem g (mem_univ w))
  have huc : IsCompact (u '' univ) := isCompact_univ.image hu
  have hud : diam (u '' univ) = 2 := by
    apply le_antisymm
    · apply diam_le_of_forall_dist_le (by norm_num)
      rintro _ ⟨a,_,rfl⟩ _ ⟨b,_,rfl⟩
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by norm_num [hun])
    exact (hpair z w he).symm.trans_le (dist_le_diam_of_mem huc.isBounded
      (mem_image_of_mem u (mem_univ z)) (mem_image_of_mem u (mem_univ w)))
  have hcov : StrictMultiCover (u '' univ) s (2*s + Module.finrank ℝ H - 1) := by
    rw [← coverBelow_diam,hud]
    apply half_ball_cover huc (by norm_num) _ hs
    rintro _ ⟨a,_,rfl⟩
    norm_num [hun]
  have hgc := hcov.transfer isCompact_univ hu hg (hD.trans_eq (hgd.trans hd).symm)
    (fun a _ b _ hab => (hpair a b (hab.trans (hgd.trans hd))).trans hud.symm)
  refine hgc.extend hc ⟨_,mem_image_of_mem g (mem_univ z)⟩ hsub hgd (hD.trans_eq hd.symm) ?_
  intro a ha b hb hab
  obtain ⟨t,ht⟩ := hend a ha b hb (hab.trans hd)
  exact ⟨t,mem_univ _,ht⟩

end Transfer

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] {T : E →ₗ[ℝ] G}

/-- The normalization of the scalar formula fixes both the sum and the
difference of the lifted projectors in norm. -/
private theorem lifted_lengths (hP : ProjectorPairs C T (D^2/2) D)
    (hsph : ∀ x ∈ C, ‖x‖^2 = 2/3) {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    (hd : dist (T x) (T y) = D) : ‖x-y‖^2 = 2 ∧ ‖x+y‖^2 = 2/3 := by
  obtain ⟨t,ht⟩ := hP.scalar x hx y hy hd
  change (D^2/2) • (x-y) - LinearMap.adjoint T (T (x-y)) = _ at ht
  have he := congrArg (fun u => ⟪u,x-y⟫_ℝ) ht
  have ho : ⟪x+y,x-y⟫_ℝ = 0 := by
    rw [inner_add_left,inner_sub_right,inner_sub_right,real_inner_comm x y,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hsph x hx,hsph y hy]
    ring
  change ⟪(D^2/2) • (x-y) - LinearMap.adjoint T (T (x-y)),x-y⟫_ℝ = ⟪t • (x+y),x-y⟫_ℝ at he
  rw [inner_sub_left,real_inner_smul_left,LinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_smul_left,ho,mul_zero,
    map_sub,← dist_eq_norm (T x) (T y),hd] at he
  have h2 : ‖x-y‖^2 = 2 := mul_left_cancel₀ hP.positive.ne' (by linarith only [he])
  refine ⟨h2,?_⟩
  rw [norm_add_sq_real]
  rw [norm_sub_sq_real] at h2
  linarith [hsph x hx,hsph y hy]

/-- The second endpoint has the same image norm for every choice of
neighbor of the first endpoint. -/
private theorem neighbor_sq (hP : ProjectorPairs C T (D^2/2) D)
    (hsph : ∀ x ∈ C, ‖x‖^2 = 2/3) {x y z : E} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : dist (T x) (T y) = D) (hxz : dist (T x) (T z) = D) :
    ‖T y‖^2 = ‖T z‖^2 := by
  by_cases h : y = z
  · rw [h]
  obtain ⟨t,ht⟩ := hP.scalar x hx y hy hxy
  obtain ⟨u,hu⟩ := hP.scalar x hx z hz hxz
  have he := (pair_scalar_nonpos hP.positive (hP.spherical x hx y hy) (hP.spherical x hx z hz)
    (hxy.trans hxz.symm) h ht hu (hP.differences y hy z hz)).1
  have ht' := pair_scalar_norm (hP.spherical x hx y hy) ht
  have hu' := pair_scalar_norm (hP.spherical x hx z hz) hu
  rw [he,(lifted_lengths hP hsph hx hy hxy).2] at ht'
  rw [(lifted_lengths hP hsph hx hz hxz).2] at hu'
  linarith

/-- When the scalar vanishes, the retained difference has full length
in a half-diameter ball. Otherwise the sum lies in the orthogonal
complement of the kernel by self-adjointness. -/
private theorem kernel_antipodes (hP : ProjectorPairs C T (D^2/2) D)
    (hsph : ∀ x ∈ C, ‖x‖^2 = 2/3)
    (hr : ∀ x ∈ C, ‖(LinearMap.ker (projectorDefect T (D^2/2))).starProjection x‖^2 ≤ 1/2)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) (hd : dist (T x) (T y) = D) :
    let K := LinearMap.ker (projectorDefect T (D^2/2))
    K.orthogonalProjectionOnto x = -K.orthogonalProjectionOnto y ∧
    (K.orthogonalProjectionOnto x = 0 → ‖T x‖^2 - ‖T y‖^2 ≠ 0) := by
  let A := projectorDefect T (D^2/2)
  let K := LinearMap.ker A
  obtain ⟨t,ht⟩ := hP.scalar x hx y hy hd
  obtain ⟨hsub,hadd⟩ := lifted_lengths hP hsph hx hy hd
  change A (x-y) = t • (x+y) at ht
  by_cases h0 : t = 0
  · have hm : x-y ∈ K := by
      change A (x-y) = 0
      rw [ht,h0,zero_smul]
    have he : K.starProjection x - K.starProjection y = x-y := by
      rw [← map_sub,Submodule.starProjection_eq_self_iff.mpr hm]
    have hlen : ‖K.starProjection x - K.starProjection y‖^2 = 2 := by rw [he,hsub]
    have hsum : K.starProjection x + K.starProjection y = 0 := by
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      apply le_antisymm _ (sq_nonneg _)
      rw [norm_add_sq_real]
      rw [norm_sub_sq_real] at hlen
      have h1 : ‖K.starProjection x‖^2 ≤ 1/2 := hr x hx
      have h2 : ‖K.starProjection y‖^2 ≤ 1/2 := hr y hy
      linarith
    have hneg := eq_neg_of_add_eq_zero_right hsum
    refine ⟨Subtype.ext (eq_neg_of_add_eq_zero_left hsum),?_⟩
    intro hz
    have hx0 : K.starProjection x = 0 := congrArg Subtype.val hz
    simp [hneg,hx0] at hlen
  · have he (v w : E) : ⟪A v,w⟫_ℝ = (D^2/2) * ⟪v,w⟫_ℝ - ⟪T v,T w⟫_ℝ := by
      change ⟪(D^2/2) • v - LinearMap.adjoint T (T v),w⟫_ℝ = _
      rw [inner_sub_left,real_inner_smul_left,LinearMap.adjoint_inner_left]
    have ho : x+y ∈ Kᗮ := by
      rw [K.mem_orthogonal']
      intro u hu
      change A u = 0 at hu
      have hh : ⟪A (x-y),u⟫_ℝ = ⟪A u,x-y⟫_ℝ := by
        rw [he,he,real_inner_comm (x-y) u,real_inner_comm (T (x-y)) (T u)]
      rw [ht,hu,inner_zero_left,real_inner_smul_left] at hh
      exact (mul_eq_zero.mp hh).resolve_left h0
    have hz : K.orthogonalProjectionOnto (x+y) = 0 :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr ho
    rw [map_add] at hz
    refine ⟨eq_neg_of_add_eq_zero_left hz,?_⟩
    intro _ hn
    have hh := pair_scalar_norm (T := T) (δ := D^2/2) (hP.spherical x hx y hy) ht
    rw [hadd] at hh
    exact h0 (by linarith)

/-- The oriented-pair map takes values in the product of the kernel
and a real line. Opposite vectors in this space have a common norm, so
normalization gives the required sphere map. -/
private theorem kernel_bound (hc : IsCompact C) (hD : 0 < D) (hd : diam (T '' C) = D)
    (hP : ProjectorPairs C T (D^2/2) D)
    (hsph : ∀ x ∈ C, ‖x‖^2 = 2/3)
    (hr : ∀ x ∈ C, ‖(LinearMap.ker (projectorDefect T (D^2/2))).starProjection x‖^2 ≤ 1/2)
    (hs : 1 ≤ s) :
    StrictMultiCover (T '' C) s (2*s + Module.finrank ℝ (LinearMap.ker (projectorDefect T (D^2/2)))) := by
  let K := LinearMap.ker (projectorDefect T (D^2/2))
  let P := (C ×ˢ C) ∩ {z : E × E | dist (T z.1) (T z.2) = D}
  have ht := T.continuous_of_finiteDimensional
  have hp : IsCompact P := (hc.prod hc).inter_right
    (isClosed_eq ((ht.comp continuous_fst).dist (ht.comp continuous_snd)) continuous_const)
  let : CompactSpace P := isCompact_iff_compactSpace.mp hp
  let x (z : P) := z.val.1
  let y (z : P) := z.val.2
  have hx : Continuous x := continuous_fst.comp continuous_subtype_val
  have hy : Continuous y := continuous_snd.comp continuous_subtype_val
  have hxm (z : P) : x z ∈ C := z.property.1.1
  have hym (z : P) : y z ∈ C := z.property.1.2
  have hxy (z : P) : dist (T (x z)) (T (y z)) = D := z.property.2
  let g (z : P) := T (x z)
  let f (z : P) : WithLp 2 (K × ℝ) :=
    WithLp.toLp 2 (K.orthogonalProjectionOnto (x z), ‖T (x z)‖^2 - ‖T (y z)‖^2)
  have hf : Continuous f :=
    (WithLp.prod_continuous_toLp 2 K ℝ).comp ((K.orthogonalProjectionOnto.continuous.comp hx).prodMk
      (((ht.comp hx).norm.pow 2).sub ((ht.comp hy).norm.pow 2)))
  have hne (z : P) : f z ≠ 0 := by
    intro hz
    have h1 : K.orthogonalProjectionOnto (x z) = 0 := congrArg WithLp.fst hz
    have h2 : ‖T (x z)‖^2 - ‖T (y z)‖^2 = 0 := congrArg WithLp.snd hz
    exact (kernel_antipodes hP hsph hr (hxm z) (hym z) (hxy z)).2 h1 h2
  have hopp (z w : P) (he : dist (g z) (g w) = D) : f z = -f w := by
    change dist (T (x z)) (T (x w)) = D at he
    have hn := (kernel_antipodes hP hsph hr (hxm z) (hxm w) he).1
    have hz := neighbor_sq hP hsph (hxm z) (hym z) (hxm w) (hxy z) he
    have hw := neighbor_sq hP hsph (hxm w) (hym w) (hxm z) (hxy w) ((dist_comm _ _).trans he)
    unfold f
    rw [hz,hw,hn,← WithLp.toLp_neg]
    simp [K]
  have hend : ∀ u ∈ T '' C, ∀ v ∈ T '' C, dist u v = D → ∃ z, g z = u := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hab
    exact ⟨⟨(a,b),⟨ha,hb⟩,hab⟩,rfl⟩
  have hb := antipodal_cover (hc.image ht) hD hd g (ht.comp hx)
    (fun z => ⟨x z,hxm z,rfl⟩) hend f hf hne hopp hs
  rw [(WithLp.linearEquiv 2 ℝ (K × ℝ)).finrank_eq,Module.finrank_prod,
    Module.finrank_self,← Nat.add_assoc,Nat.add_sub_cancel] at hb
  exact hb

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {p : V → E}

omit [FiniteDimensional ℝ G] in
/-- Under strict diameter loss, 2s plus the dimension of the defect
kernel suffices for every multiplicity s ≥ 1. -/
theorem affine_loss_kernel_cover (h : ProjectorModel p) (b : G) (hD : 0 < D)
    (hd : diam (T '' (p '' sphere (0 : V) 1)) = D)
    (hloss : D < Real.sqrt 2 * ‖T.toContinuousLinearMap‖) (hs : 1 ≤ s) :
    StrictMultiCover ((fun z => T z + b) '' (p '' sphere (0 : V) 1)) s
      (2*s + Module.finrank ℝ (LinearMap.ker (projectorDefect T.rangeRestrict (D^2/2)))) := by
  let C := p '' sphere (0 : V) 1
  let R := T.rangeRestrict
  have hR : diam (R '' C) = D := by
    have hi : Isometry (Subtype.val : LinearMap.range T → G) := isometry_subtype_coe
    rw [← hi.diam_image,Set.image_image]
    exact hd
  have hneg : ∃ v : E, (D^2/2) * ‖v‖ ^ 2 < ‖R v‖ ^ 2 := negative_defect hD hloss
  have hP := h.projector_pairs hD hR
  have hbal := h.balanced_kernel hP hneg
  have hsph : ∀ x ∈ C, ‖x‖^2 = 2/3 := by
    rintro _ ⟨x,hx,rfl⟩
    exact h.norm_sq (by simpa using hx)
  have hr : ∀ x ∈ C, ‖(LinearMap.ker (projectorDefect R (D^2/2))).starProjection x‖^2 ≤ 1/2 := by
    intro x hx
    have hh := pow_le_pow_left₀ (norm_nonneg _) (balanced_radius h.compact hbal hx) 2
    rw [div_pow,h.diam_sq] at hh
    exact hh.trans (by norm_num)
  have hcov := kernel_bound h.compact hD hR hP hsph hr hs
  have hg : Continuous (fun z => T z + b) := T.continuous_of_finiteDimensional.add continuous_const
  have he : diam ((fun z => T z + b) '' C) = D := by
    have hi : Isometry (fun z : G => z + b) := Isometry.of_dist_eq fun z w => dist_add_right _ _ _
    simpa only [Set.image_image] using (hi.diam_image (T '' C)).trans hd
  apply hcov.transfer h.compact R.continuous_of_finiteDimensional hg (hD.trans_eq he.symm)
  intro z _ w _ hzw
  rw [dist_add_right] at hzw
  exact hzw.trans (he.trans hR.symm)

omit [FiniteDimensional ℝ G] in
theorem affine_loss_kernel_upper (h : ProjectorModel p) (b : G) (hD : 0 < D)
    (hd : diam (T '' (p '' sphere (0 : V) 1)) = D)
    (hloss : D < Real.sqrt 2 * ‖T.toContinuousLinearMap‖) (hs : 1 ≤ s) :
    let X := (fun z => T z + b) '' (p '' sphere (0 : V) 1)
    coverNumber X (diam X) s ≤
      2*s + Module.finrank ℝ (LinearMap.ker (projectorDefect T.rangeRestrict (D^2/2))) :=
  CoverBelow.number_le (h.affine_loss_kernel_cover b hD hd hloss hs)

end BorsukParity.ProjectorModel
