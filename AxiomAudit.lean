import BorsukParity
import Lean.Util.CollectAxioms

open Lean

#print BorsukFormal.StrictPartition
#print axioms BorsukParity.sphere_parity
#print axioms BorsukParity.borsuk_bound
#print axioms BorsukParity.cover_parity
#print axioms BorsukParity.borsuk_parity
#print axioms BorsukParity.borsuk_nine
#print axioms BorsukParity.borsuk_ten
#print axioms BorsukParity.borsuk_eleven
#print axioms BorsukParity.middle_gap
#print axioms BorsukParity.middle_unique
#print axioms BorsukParity.chord_cap_width
#print axioms BorsukParity.partition_of_selection_and_repairs
#print axioms BorsukParity.partition_of_patch_probability
#print axioms BorsukParity.borsuk_of_patch_probability
#print axioms BorsukParity.polar_variance_bound
#print axioms BorsukParity.polar_pair_minimum
#print axioms BorsukParity.meshScan_minimum
#print axioms BorsukParity.polar_pair_mesh
#print axioms BorsukParity.polarMesh_of_right_bounds
#print axioms BorsukParity.PolarField.pairedPatchBound_of_mesh
#print axioms BorsukParity.width_average
#print axioms BorsukParity.SphereLaw.width_ratio_step
#print axioms BorsukParity.PolarField.paired_raw_width
#print axioms BorsukParity.PolarField.variation_of_contact
#print axioms BorsukParity.PolarField.contact_energy
#print axioms BorsukParity.PolarField.pairedPatchBound_of_averaging
#print axioms BorsukParity.PolarField.pairedPatchBound_of_variation
#print axioms BorsukParity.polar_pair_bound_of_finite
#print axioms BorsukParity.compact_pair_of_finite
#print axioms BorsukParity.patch_probability_of_finite_pair
#print axioms BorsukParity.latitude_bound
#print axioms BorsukParity.strictMultiCover_closure_iff
#print axioms BorsukParity.strictMultiCover_contraction_iff
#print axioms BorsukParity.strictPartition_contraction_iff
#print axioms BorsukParity.strictMultiCover_hull_iff
#print axioms BorsukParity.strictPartition_hull_iff
#print axioms BorsukParity.near_equidistant_bound
#print axioms BorsukParity.borsuk_of_paired_probability
#print axioms BorsukParity.TrialData.all_valid
#print axioms BorsukParity.TrialData.lights_valid
#print axioms BorsukParity.center_law
#print axioms BorsukParity.illumination_of_single_patch
#print axioms BorsukParity.TrialData.table_illumination
#print axioms BorsukParity.frequent_sample
#print axioms BorsukParity.multicover_of_polar
#print axioms BorsukParity.TrialData.table_limit
#print axioms BorsukParity.TrialData.table_partition
#print axioms BorsukParity.TrialData.table_partition_of_balanced
#print axioms BorsukParity.Multi.split_le_half
#print axioms BorsukParity.Multi.event_law
#print axioms BorsukParity.Multi.sample_budget
#print axioms BorsukParity.Multi.cover
#print axioms BorsukParity.TrialData.multi_valid
#print axioms BorsukParity.TrialData.table_multicover
#print axioms BorsukParity.exists_cotangent_law
#print axioms BorsukParity.SphereLaw.coord_map
#print axioms BorsukParity.SphereLaw.coord_second
#print axioms BorsukParity.SphereLaw.cap_step
#print axioms BorsukParity.SphereLaw.fiber_antipodal
#print axioms BorsukParity.TrialData.narrow_cap
#print axioms BorsukParity.TrialData.multi_narrow_cap
#print axioms BorsukParity.TrialData.table_partition_uniform_polar
#print axioms BorsukParity.TrialData.table_multicover_uniform_polar
#print axioms BorsukParity.TrialData.CapArithmetic.balanced_success
#print axioms BorsukParity.TrialData.table_partition_large
#print axioms BorsukParity.badPatch_probability
#print axioms BorsukParity.patch_height
#print axioms BorsukParity.polar_integral
#print axioms BorsukParity.capPair_integral
#print axioms BorsukParity.polar_bound_of_finite
#print axioms BorsukParity.balanced_pole
#print axioms BorsukParity.balanced_finite_polar
#print axioms BorsukParity.balanced_spectral_sum
#print axioms BorsukParity.latitude_estimate_of_retained_pairs
#print axioms BorsukParity.latitude_estimate_of_targets
#print axioms BorsukParity.latitude_target_integral
#print axioms BorsukParity.latitude_partition_rate
#print axioms BorsukParity.latitude_multicover_rate
#print axioms BorsukParity.latitude_illumination_rate
#print axioms BorsukParity.SphereLaw.lat_uniform
#print axioms BorsukParity.latitude_samplers
#print axioms BorsukParity.HasLatitudeSpectrum.bound
#print axioms BorsukParity.HasLatitudeSpectrum.variance
#print axioms BorsukParity.theorem15_of_spectrum
#print axioms BorsukParity.SphereLaw.sphere_pair
#print axioms BorsukParity.power_density
#print axioms BorsukParity.Degree.expansion
#print axioms BorsukParity.latitude_polynomial
#print axioms BorsukParity.Spherical.triangular
#print axioms BorsukParity.Spherical.vector_expansion
#print axioms BorsukParity.low_degrees
#print axioms BorsukParity.sphere_expansion
#print axioms BorsukParity.fiber_expansion
#print axioms BorsukParity.latitude_expansion
#print axioms BorsukParity.theorem15
#print axioms BorsukParity.theorem15_limsup
#print axioms BorsukParity.TrialData.large_partition
#print axioms BorsukParity.support_correlation
#print axioms BorsukParity.support_averaging
#print axioms BorsukParity.euclidean_isodiametric
#print axioms BorsukParity.TrialData.partition_all
#print axioms BorsukParity.TrialData.multicover_all
#print axioms BorsukParity.TrialData.limit_all
#print axioms BorsukParity.TrialData.illumination_all
#print axioms BorsukParity.latitude_minimum
#print axioms BorsukParity.field_displacement
#print axioms BorsukParity.Spherical.displacement
#print axioms BorsukParity.support_averaging_of_correlation
#print axioms BorsukParity.branching_bound
#print axioms BorsukParity.branching_eq
#print axioms BorsukParity.compact_branch_core
#print axioms BorsukParity.strata_bound
#print axioms BorsukParity.ProjectorModel.Columns.nine_partition
#print axioms BorsukParity.ProjectorModel.Columns.nine_le
#print axioms BorsukParity.ProjectorModel.Columns.eight_partition
#print axioms BorsukParity.ProjectorModel.Columns.seven_partition
#print axioms BorsukParity.ProjectorModel.Columns.high_ranks_exact
#print axioms BorsukParity.ProjectorModel.Columns.remaining_projections
#print axioms BorsukParity.ProjectorModel.Columns.affine_partition
#print axioms BorsukParity.ProjectorModel.projection_diam
#print axioms BorsukParity.ProjectorModel.projection_pair_iff
#print axioms BorsukParity.ProjectorModel.unique_lift
#print axioms BorsukParity.ProjectorModel.projectionBound_unbalanced
#print axioms borsukUlam
#print axioms BorsukParity.lower_of_chord_zeros
#print axioms BorsukParity.ProjectorModel.projection_lower
#print axioms BorsukParity.lower_of_antipodal_labels
#print axioms BorsukParity.Mixture.lower_of_witnesses
#print axioms BorsukParity.ProjectorModel.bloch_mixture
#print axioms BorsukParity.ProjectorModel.spectral_triple
#print axioms BorsukParity.ProjectorModel.orthogonal_triple
#print axioms BorsukParity.ProjectorModel.high_projection_lower
#print axioms BorsukParity.ProjectorModel.Columns.column_dimension
#print axioms BorsukParity.ProjectorModel.Columns.high_rank_lower
#print axioms BorsukParity.ProjectorModel.Columns.high_contraction_lower
#print axioms BorsukParity.ProjectorModel.balanced_iff
#print axioms BorsukParity.ProjectorModel.line_iff
#print axioms BorsukParity.ProjectorModel.plane_two
#print axioms BorsukParity.ProjectorModel.plane_three
#print axioms BorsukParity.ProjectorModel.affine_loss_cover
#print axioms BorsukParity.ProjectorModel.affine_loss_six_cover
#print axioms BorsukParity.ProjectorModel.affine_loss_kernel_cover
#print axioms BorsukParity.ProjectorModel.balanced_rank_four
#print axioms BorsukParity.ProjectorModel.affine_loss_kernel_rank
#print axioms BorsukParity.ProjectorModel.affine_loss_bounds
#print axioms BorsukParity.ProjectorModel.affine_loss_ratio
#print axioms BorsukParity.ProjectorModel.affine_top_iff
#print axioms BorsukParity.ProjectorModel.affine_top_low

-- Inspect the compiled modules, including private lemmas and auxiliary
-- declarations. Reject unexpected axioms in Lean itself, independently
-- of the format of the human-readable reports above.
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for modName in env.header.moduleNames do
    unless (`BorsukParity).isPrefixOf modName do continue
    let some idx := env.getModuleIdx? modName | throwError "missing module {modName}"
    let decls := env.header.moduleData[idx.toNat]!.constNames
    for name in decls do
      let deps ← collectAxioms name
      for ax in deps do
        unless allowed.contains ax do
          throwError "{modName}: {name} depends on forbidden axiom {ax}"
    IO.println s!"Audited {modName} ({decls.size} declarations)"
