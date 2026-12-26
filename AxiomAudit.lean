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
