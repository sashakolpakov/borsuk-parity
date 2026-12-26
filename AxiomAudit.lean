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
#print axioms BorsukParity.branching_bound
#print axioms BorsukParity.branching_eq
#print axioms BorsukParity.compact_branch_core
#print axioms BorsukParity.strata_bound
#print axioms BorsukParity.ProjectorModel.Columns.affine_partition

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
