module

public import BorsukParity.AffineKernel
public import BorsukParity.ProjectionLower
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! The asymptotic assertion of the strict-loss corollary in §26.
The kernel of the defect form gives a balanced projection. Its
multiple-cover lower bound depends on the dimension of this kernel. -/

open Set Metric BorsukFormal Filter Topology
open scoped InnerProductSpace

namespace BorsukParity.ProjectorModel

variable {V E G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ E]
  {p : V → E} {T : E →ₗ[ℝ] G} {D : ℝ} {s n : ℕ}

/-- Use the finite-dimensional range to define the kernel even for an
affine map into an infinite-dimensional target. -/
noncomputable def lossKernel (T : E →ₗ[ℝ] G) (D : ℝ) : Submodule ℝ E :=
  LinearMap.ker (projectorDefect T.rangeRestrict (D^2/2))

/-- On the kernel, the map scales all lengths by the same factor. -/
theorem lossKernel_norm {v : E} (hv : v ∈ lossKernel T D) :
    ‖T v‖^2 = D^2/2 * ‖v‖^2 := by
  let R := T.rangeRestrict
  change (D^2/2) • v - LinearMap.adjoint R (R v) = 0 at hv
  have he := congrArg (fun w => ⟪w,v⟫_ℝ) (sub_eq_zero.mp hv)
  simp only [real_inner_smul_left, LinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq] at he
  exact he.symm

/-- Every strict cover of the affine image transfers to the projected
image when the kernel contains at least two independent directions. -/
theorem kernel_cover_of_affine (h : ProjectorModel p) {b : G} (hD : 0 < D)
    (hd : diam (T '' (p '' sphere (0 : V) 1)) = D)
    (hk : 2 ≤ Module.finrank ℝ (lossKernel T D))
    (hcov : StrictMultiCover ((fun z => T z + b) '' (p '' sphere (0 : V) 1)) s n) :
    StrictMultiCover ((lossKernel T D).starProjection '' (p '' sphere (0 : V) 1)) s n := by
  let K := lossKernel T D
  have ht : Continuous (fun z => T z + b) := T.continuous_of_finiteDimensional.add continuous_const
  have he : diam ((fun z => T z + b) '' (p '' sphere (0 : V) 1)) = D := by
    have hi : Isometry (fun z : G => z + b) := Isometry.of_dist_eq fun z w => dist_add_right _ _ _
    simpa only [Set.image_image] using (hi.diam_image (T '' (p '' sphere (0 : V) 1))).trans hd
  apply hcov.transfer h.compact ht K.starProjection.continuous (h.projection_pos (W := lossKernel T D) (by omega))
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
  have hx' : ‖x‖ = 1 := by simpa using hx
  have hy' : ‖y‖ = 1 := by simpa using hy
  obtain ⟨horth,hm⟩ := (h.projection_pair_iff hk hx' hy').mp hxy
  rw [he,dist_add_right,← sq_eq_sq₀ dist_nonneg hD.le,dist_eq_norm,← map_sub,
    lossKernel_norm hm,← dist_eq_norm,h.dist_sq hx' hy',horth,norm_zero]
  ring

/-- The lower bound 2s + max(0,r−1) for a defect kernel of dimension r. -/
theorem affine_loss_lower (h : ProjectorModel p) {b : G} (hD : 0 < D)
    (hd : diam (T '' (p '' sphere (0 : V) 1)) = D)
    (hloss : D < Real.sqrt 2 * ‖T.toContinuousLinearMap‖) (hs : 1 ≤ s)
    (hcov : StrictMultiCover ((fun z => T z + b) '' (p '' sphere (0 : V) 1)) s n) :
    2*s + (Module.finrank ℝ (lossKernel T D) - 1) ≤ n := by
  let C := p '' sphere (0 : V) 1
  by_cases hk : 2 ≤ Module.finrank ℝ (lossKernel T D)
  · let R := T.rangeRestrict
    have hR : diam (R '' C) = D := by
      have hi : Isometry (Subtype.val : LinearMap.range T → G) := isometry_subtype_coe
      rw [← hi.diam_image,Set.image_image]
      exact hd
    have hneg : ∃ v : E, (D^2/2) * ‖v‖^2 < ‖R v‖^2 := negative_defect hD hloss
    have hb := h.balanced_kernel (h.projector_pairs hD hR) hneg
    have hle := (h.balanced_iff hb hk hs).mp (h.kernel_cover_of_affine hD hd hk hcov)
    change 2*s + Module.finrank ℝ (lossKernel T D) - 1 ≤ n at hle
    omega
  have hg : Continuous (fun z => T z + b) := T.continuous_of_finiteDimensional.add continuous_const
  have he : diam ((fun z => T z + b) '' C) = D := by
    have hi : Isometry (fun z : G => z + b) := Isometry.of_dist_eq fun z w => dist_add_right _ _ _
    simpa only [Set.image_image] using (hi.diam_image (T '' C)).trans hd
  have hh := two_mul_le (h.compact.image hg) (hD.trans_eq he.symm) hcov
  omega

/-- The kernel bounds of §26, including the uniform upper bound 2s+4. -/
theorem affine_loss_bounds (h : ProjectorModel p) (b : G) (hD : 0 < D)
    (hd : diam (T '' (p '' sphere (0 : V) 1)) = D)
    (hloss : D < Real.sqrt 2 * ‖T.toContinuousLinearMap‖) (hs : 1 ≤ s) :
    let X := (fun z => T z + b) '' (p '' sphere (0 : V) 1)
    2*s + (Module.finrank ℝ (lossKernel T D) - 1) ≤ coverNumber X (diam X) s ∧
    coverNumber X (diam X) s ≤ min (2*s+4)
      (min (2*s + Module.finrank ℝ (lossKernel T D)) (2*s + Module.finrank ℝ (LinearMap.range T) - 1)) := by
  let C := p '' sphere (0 : V) 1
  have hg : Continuous (fun z => T z + b) := T.continuous_of_finiteDimensional.add continuous_const
  have he : diam ((fun z => T z + b) '' C) = D := by
    have hi : Isometry (fun z : G => z + b) := Isometry.of_dist_eq fun z w => dist_add_right _ _ _
    simpa only [Set.image_image] using (hi.diam_image (T '' C)).trans hd
  exact ⟨h.affine_loss_lower hD hd hloss hs
    (coverNumber_spec (h.compact.image hg) (hD.trans_eq he.symm) s),
    le_min (CoverBelow.number_le (h.affine_loss_six_cover b hD hd hloss hs))
      (le_min (h.affine_loss_kernel_upper b hD hd hloss hs)
        (CoverBelow.number_le (h.affine_loss_cover b hD hd hloss hs)))⟩

/-- The ratio of the minimum number of strict labels to multiplicity
converges to two for every affine image with strict diameter loss. -/
theorem affine_loss_ratio (h : ProjectorModel p) (b : G) (hD : 0 < D)
    (hd : diam (T '' (p '' sphere (0 : V) 1)) = D)
    (hloss : D < Real.sqrt 2 * ‖T.toContinuousLinearMap‖) :
    let X := (fun z => T z + b) '' (p '' sphere (0 : V) 1)
    Tendsto (fun s : ℕ => (coverNumber X (diam X) s : ℝ) / s) atTop (𝓝 2) := by
  let X := (fun z => T z + b) '' (p '' sphere (0 : V) 1)
  have hlim : Tendsto (fun s : ℕ => 2 + (4:ℝ) / s) atTop (𝓝 2) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (4:ℝ)).const_add 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_ge_atTop 1] with s hs
    have hl : 2*s ≤ coverNumber X (diam X) s :=
      (Nat.le_add_right _ _).trans (h.affine_loss_bounds b hD hd hloss hs).1
    apply (le_div_iff₀ (by positivity : (0:ℝ) < s)).mpr
    exact_mod_cast hl
  · filter_upwards [eventually_ge_atTop 1] with s hs
    have hu : coverNumber X (diam X) s ≤ 2*s + 4 :=
      (h.affine_loss_bounds b hD hd hloss hs).2.trans (min_le_left _ _)
    have hp : (0:ℝ) < s := by positivity
    apply (div_le_iff₀ hp).mpr
    rw [add_mul,div_mul_cancel₀ _ hp.ne']
    exact_mod_cast hu

end BorsukParity.ProjectorModel
