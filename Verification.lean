import Main
import Verification.NumberedPaperAudit

/-!
# Checks for arXiv:2611.01004v3

Read the declarations and proof terms accepted by Lean. The public six-coordinate
statement is checked against both the paired formulation and the revised HFM
statement. We also check the types of intermediate estimates, traverse all
project theorems for their axioms, and check the use of specific estimates.

A positive dependency test follows definition and proof bodies, including
their internal type annotations. Exclusions also inspect declaration types.
These tests supplement the kernel check. Reading the mathematical statement
against the manuscript is a separate task.
-/

open Lean
namespace RVPVerification

/-- Names are collected by origin module, including private theorems, generated
auxiliaries and proof terms adapted by metaprograms. -/
private def members (env : Environment) (root : Name) : Array (Name × Array Name) := Id.run do
  let mut result := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if root.isPrefixOf m then
      result := result.push (m, d.constNames)
  return result

private def standard (n : Name) : Bool :=
  #[``propext, ``Classical.choice, ``Quot.sound].contains n

/-- Also traverse types and bodies directly in the checked environment.
Use neither the precomputed axiom extension nor a prefix filter on this walk.
The optional stop set, when present, restricts the dependency diagram to
modules of the audited project and has no effect on the axiom check. -/
private def traceGraph (env : Environment) (seeds : Array Name)
    (restrictTo : Option NameSet := none) (bodiesOnly : Bool := false) : NameSet × NameSet × NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut axs : NameSet := {}
  let mut missing : NameSet := {}
  let mut todo := seeds
  let kernel := env.checked.get
  repeat
    if todo.isEmpty then break
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    if let some withinProject := restrictTo then
      if !withinProject.contains n then continue
    seen := seen.insert n
    let some ci := kernel.find? n | do
      missing := missing.insert n
      continue
    unless bodiesOnly do todo := todo ++ ci.type.getUsedConstants
    match ci with
    | .axiomInfo _  => axs := axs.insert n
    | .inductInfo i => unless bodiesOnly do todo := todo ++ i.ctors.toArray
    | _ =>
      if let some v := ci.value? (allowOpaque := true) then
        todo := todo ++ v.getUsedConstants
  return (seen, axs, missing)

private def names (s : NameSet) := s.toArray.qsort Name.lt
private def noEarlierGlobal : List Name := [`HFM.theorem_1_1,
  `HFM.MainChain.relativistic_finite_horizon_exists,
  `HFM.MainChain.nr_finite_horizon_exists,
  `ArXivV3.Paper.theorem_1_1_v3,
  `ArXivV3.theorem_1_1_v3,
  `HFM.Revised.V3Chain.theorem_1_1_v3,
  `HFM.Revised.V3Chain.finite_mass_global,
  `HFM.Revised.V3Continuation.extend,
  `HFM.Revised.V3Continuation.proposition_6_2,
  `HFM.Revised.theorem_1_1,
  `HFM.Revised.theorem_1_1_manuscript,
  `HFM.Revised.nr_finite_horizon_exists,
  `HFM.Revised.rel_unbounded_open_lifespan,
  `HFM.Revised.nr_global_approximants,
  `HFM.Revised.nr_global_exists_unique,
  `HFM.Revised.local_exists_value_time,
  `HFM.Revised.Numbered.proposition_2_2,
  `HFM.Revised.Numbered.energy_blowup,
  `HFM.Revised.Numbered.momentum_blowup,
  `HFM.Revised.Numbered.proposition_6_2,
  `HFM.Revised.Numbered.proposition_6_2_bounds,
  `HFM.Revised.Numbered.lemma_6_6,
  `HFM.Revised.Numbered.spatial_truncations_exist,
  `HFM.Revised.V3Local.theorem_1_1_v3,
  `HFM.Revised.V3Local.nr_global,
  `HFM.Revised.V3Local.spatial_limit,
  `HFM.Revised.V3Local.eq_6_31,
  `HFM.Revised.Numbered.lemma_6_5,
  `ArXivV3.Paper.v3_submission,
  `HFM.Revised.V3Local.rvp_global,
  `HFM.Revised.V3Local.proposition_2_2,
  `HFM.Revised.V3Local.energy_blowup]

private def bothSteps : List Name := [`ArXivV3.Details.Mollified.kernel_swap,
  `ArXivV3.Details.eq_2_7,
  `ArXivV3.Details.Regularization.Cloud.ensemble,
  `ArXivV3.Details.Regularization.regularized,
  `ArXivV3.Details.Regularization.Approximation.uniform_interval,
  `ArXivV3.Details.Regularization.Approximation.conditional,
  `ArXivV3.Details.Regularization.page_8_family,
  `ArXivV3.Details.Regularization.extract,
  `ArXivV3.Details.Regularization.phase_limits,
  `ArXivV3.Details.Regularization.identify,
  `ArXivV3.Details.Regularization.limit_field,
  `ArXivV3.Details.Regularization.page_9_limit,
  `ArXivV3.Details.Mollified.standard,
  `ArXivV3.Details.eq_2_6,
  `ArXivV3.Details.Regularization.uniform_restart,
  `ArXivV3.Details.Regularization.local_time,
  `ArXivV3.Details.Regularization.energy_blowup,
  `ArXivV3.Details.Regularization.extend,
  `ArXivV3.Details.Regularization.proposition_2_2,
  `ArXivV3.Page41.rvp_global,
  `ArXivV3.Page41.from_5_5,
  `HFM.Revised.V3Local.Exterior.lemma_6_5,
  `HFM.Revised.V3Local.Exterior.absorption,
  `HFM.Revised.V3Local.Exterior.absorb,
  `HFM.Revised.V3Local.Exterior.large_radius,
  `HFM.Revised.V3Local.Exterior.eq_6_26,
  `HFM.Revised.V3Local.Exterior.eq_6_27_28,
  `HFM.Revised.V3Local.Exterior.hit_measurable,
  `HFM.Revised.V3Local.Exterior.stopped_eq,
  `HFM.Revised.V3Local.Exterior.eq_6_29,
  `HFM.Revised.V3Local.Exterior.eq_6_30,
  `HFM.Revised.V3Local.Exterior.first_hit,
  `HFM.Revised.V3Local.Exterior.pairing,
  `HFM.Revised.V3Local.Exterior.tail_bound,
  `HFM.Revised.V3Local.Exterior.change_of_variables,
  `HFM.Revised.transported_potential_le,
  `HFM.Revised.spatial_tail_potential_le,
  `HFM.Revised.Page45.eq_6_31,
  `HFM.Revised.Page45.approximants,
  `HFM.Revised.Page45.spatial_limit,
  `HFM.Revised.V3Page44.extend,
  `HFM.Revised.V3Page44.momentum_blowup,
  `HFM.Revised.V3Page44.proposition_6_2,
  `HFM.Revised.Page45.finite_mass_global,
  `HFM.Revised.Page45.proposition_6_4,
  `HFM.Revised.V3Page44.lemma_6_6,
  `HFM.Revised.V3Page44.conditional_6_32,
  `HFM.Revised.Page45.nr_global,
  `ArXivV3.Paper.statement_iff,
  `HFM.Revised.V3Single.eq_6_33,
  `HFM.Revised.Page45.both,
  `ArXivV3.Paper.future_iff]

private def avoid : List Name := noEarlierGlobal ++ [
  `ArXivV3.Paper.theorem_1_1, `ArXivV3.Paper.theorem_1_1_archive,
  `ArXivV3.Paper.v3_mollified, `ArXivV3.Details.Regularization.both,
  `HFM.Revised.V3Local.segment_exists, `HFM.Revised.V3Local.Segment.past,
  `HFM.Revised.V3Local.NR.extend, `HFM.Revised.V3Local.NR.proposition_6_2,
  `HFM.Revised.V3Local.NR.conditional_bounds, `HFM.Revised.V3Local.conditional_6_32,
  `HFM.Revised.V3Local.finite_mass_global,`HFM.Revised.V3Local.lemma_6_6,
  `HFM.Revised.V3Local.Submission.nr_global,`HFM.Revised.V3Local.Submission.spatial_limit]

private def on44 : List Name := [
  `ArXivV3.Details.Mollified.kernel_swap,
  `ArXivV3.Details.Regularization.Cloud.ensemble44,
  `ArXivV3.Details.Regularization.regularized44,
  `ArXivV3.Details.Regularization.Approximation44.conditional,
  `ArXivV3.Details.Regularization.Approximation44.uniform_interval,
  `ArXivV3.Details.Regularization.page_44_family,
  `ArXivV3.Details.Regularization.extract44,
  `ArXivV3.Details.Page44.eq_2_7_nr,
  `ArXivV3.Details.Regularization.phase_limits44,
  `ArXivV3.Details.Regularization.limit_field44,
  `ArXivV3.Details.Regularization.identify44,
  `ArXivV3.Details.Regularization.page_44_limit]

private def continuation : List Name := on44 ++ [
  `ArXivV3.Details.Mollified.standard,
  `ArXivV3.Details.Regularization.local_time44,
  `ArXivV3.Details.Page44.eq_2_6_nr,
  `ArXivV3.Details.Page44.bounds,
  `ArXivV3.Details.Page44.joined_c1,
  `ArXivV3.Details.Page44.paste,
  `HFM.Revised.V3Page44.extend]

private def chain : List Name := [
  `ArXivV3.Moment.eq_4_39, `ArXivV3.Lattice.eq_5_5,
  `ArXivV3.Page41.on_cutoffs, `ArXivV3.Page41.label_force,
  `ArXivV3.Page41.label_work, `ArXivV3.Page41.maximal_log, `ArXivV3.Page41.tails,
  `ArXivV3.Page41.force_profile, `ArXivV3.Page41.energy_profile,
  `ArXivV3.Page41.eq_5_15, `ArXivV3.Action.eq_5_16,
  `ArXivV3.Details.eq_4_20, `HFM.Revised.Numbered.Family.lemma_5_3,
  `ArXivV3.Page41.phase_cap, `ArXivV3.Page41.integrate_action,
  `ArXivV3.Page41.annulus, `ArXivV3.Page41.rho_j, `ArXivV3.Page41.last_two,
  `ArXivV3.Page41.step1, `ArXivV3.Page41.step2, `ArXivV3.Page41.work_estimate,
  `ArXivV3.Page41.proposition_5_5]

private def noShortcuts : List Name := avoid ++ [
  `ArXivV3.Paper.theorem_1_1_both_mollified,
  `HFM.Revised.V3Page44.both, `HFM.Revised.V3Page44.paper,
  `ArXivV3.Details.Regularization.rvp_global, `HFM.Revised.V3Local.from_5_5,
  `HFM.Revised.Numbered.proposition_5_5, `HFM.RevisedReplay.proposition_5_4_port,
  `HFM.Evolution.Complete54.proposition_5_4_candidate,
  `HFM.Evolution.Complete54.actual_interaction_finite,
  `HFM.Evolution.Complete54.actual_interaction_tail_bound,
  `HFM.MinimalKernelPort.«HFM.Evolution.Complete54.proposition_5_4_candidate»,
  `HFM.MinimalKernelPort.«HFM.Evolution.Complete54.actual_interaction_finite»,
  `HFM.MinimalKernelPort.«HFM.Evolution.Complete54.actual_interaction_tail_bound»,
  `HFM.MinimalKernelPort.«HFM.Evolution.Complete54.uniform_force_profile_properties»,
  `HFM.MinimalKernelPort.«HFM.Evolution.Complete54.energy_tail_profile_bound»,
  `HFM.MinimalKernelPort.«HFM.Evolution.Complete51.truncated_full_force_work_bound»,
  `HFM.MinimalKernelPort.«HFM.Evolution.Complete51.actual_maximal_log_moment_bound»,
  `HFM.MinimalKernelPort.«HFM.Evolution.Complete51.force_tail_uniform_from_actual_spatial_tightness»,
  `HFM.MinimalKernelPort.«HFM.Evolution.Remaining.Lemma51GeometryReplay.original_lemma_5_1»,
  `HFM.MinimalKernelPort.«HFM.Evolution.lemma_5_1»,
  `HFM.Revised.Numbered.lemma_5_2, `HFM.Revised.Numbered.Family.lemma_5_2,
  `ArXivV3.Details.eq_5_15]

private def massSteps : List Name := [
  `ArXivV3.eq_6_12, `HFM.Revised.Page45.high_field,
  `HFM.Revised.Page45.eq_6_13, `ArXivV3.Details.eq_6_14,
  `ArXivV3.Details.Mass.interior_mass_law, `ArXivV3.Details.eq_6_15,
  `HFM.Revised.Page45.source_lower, `HFM.Revised.Page45.integrate_mass,
  `HFM.Revised.Page45.exhaust_interior, `HFM.Revised.Page45.whole_mass,
  `ArXivV3.Details.eq_6_17, `ArXivV3.Details.eq_6_18,
  `HFM.Revised.Page45.packing, `HFM.Revised.Page45.scaled_sphere_initial_radius,
  `HFM.Revised.Page45.middle, `HFM.Revised.Page45.raw_bound,
  `HFM.Revised.Page45.eq_6_10, `HFM.Revised.Page45.coefficients]

private def avoidNR : List Name := noShortcuts ++ [
  `ArXivV3.Paper.theorem_1_1_action,
  `ArXivV3.Page41.both, `HFM.Revised.V3Page44.approximants,
  `HFM.Revised.V3Page44.spatial_limit, `HFM.Revised.V3Page44.nr_global,
  `HFM.Revised.V3Page44.finite_mass_global, `HFM.Revised.V3Chain.bounded_Q_of_finite_mass,
  `HFM.Revised.V3Local.Submission.eq_6_31, `HFM.Revised.Numbered.proposition_6_4,
  `HFM.Revised.Numbered.lemma_6_3, `HFM.Revised.Numbered.lemma_6_3_coefficients,
  `HFM.Revised.Numbered.Terminal.pointwise, `HFM.Revised.Numbered.Terminal.active_high_density_bound,
  `HFM.Revised.Numbered.Terminal.active_low_force_remainder_uniform,
  `HFM.MinimalKernelPort.«HFM.Evolution.Remaining.NRAssembly.Impulse.lemma_6_3_impulse_candidate»,
  `HFM.MinimalKernelPort.«HFM.Evolution.Remaining.lemma_6_2»,
  `HFM.MinimalKernelPort.«HFM.Evolution.Remaining.Packing62.complete_lemma_6_2_second»,
  `HFM.MinimalKernelPort.«HFM.Evolution.Remaining.First62ForAssembly.lemma_6_2_first_clause»,
  `HFM.MinimalKernelPort.«HFM.Evolution.Remaining.Remainder62ForPacking.active_high_density_bound»,
  `HFM.MinimalKernelPort.«HFM.Evolution.Remaining.First62ForAssembly.active_high_density_bound»,
  `HFM.MinimalKernelPort.«HFM.Evolution.Remaining.First62ForAssembly.active_low_massTransverse_fatou»]

set_option Elab.async false in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let original := members env `HFM
  let added := members env `V3
  unless original.size == 146 do throwError "Expected 146 archive modules, found {original.size}"
  let own := members env `V3Local
  unless added.size == 20 do throwError "Expected 20 V3 modules, found {added.size}"
  unless own.size == 24 do throwError "Expected 24 V3Local modules, found {own.size}"
  let roots := #[`PaperDetails, `Theorem11, `Page44, `Action41, `Steps45,
    `Coordinates, `Main, `Verification.NumberedPaperAudit]
  let mut top := #[]
  for root in roots do
    let found := members env root
    unless found.size == 1 do throwError "Expected one module {root}"
    top := top ++ found
  let mut project : NameSet := {}
  let mut proofs := #[]
  for (group, modules) in [("HFM", original), ("V3", added), ("V3Local", own), ("paper", top)] do
    let mut localProofs := #[]
    let mut count : Nat := 0
    for (_, entries) in modules do
      for n in entries do
        let some ci := env.checked.get.find? n | throwError "Missing declaration {n}"
        project := project.insert n
        count := count + 1
        if let .axiomInfo _ := ci then throwError "Local axiom {n}"
        if let .thmInfo _ := ci then
          localProofs := localProofs.push n
          let axs ← collectAxioms n
          for ax in axs do
            unless standard ax do throwError "Nonstandard axiom {ax} in {n}"
    let dedup := localProofs.foldl (fun (s : NameSet) n => s.insert n) {}
    logInfo m!"SUMMARY {group} modules={modules.size} constants={count} theorems={localProofs.size} distinct={dedup.toArray.size}"
    proofs := proofs ++ localProofs
  let (visited, axiomsFound, missing) := traceGraph env proofs
  unless missing.isEmpty do throwError "Unresolved constants: {names missing}"
  for ax in names axiomsFound do
    unless standard ax do throwError "Nonstandard axiom in raw theorem closure: {ax}"
  -- Elaboration may use recursive metaprograms. They must not occur in the
  -- checked mathematical declarations or their transitive dependencies.
  for n in names visited do
    if project.contains n then
      let some ci := env.checked.get.find? n | throwError "Missing project declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial dependency {n}"
      if let .opaqueInfo _ := ci then throwError "Opaque project dependency {n}"
  logInfo "PASS no project-local unsafe, partial or opaque dependency in theorem closures"
  let distinctProofs := proofs.foldl (fun (s : NameSet) n => s.insert n) {}
  logInfo m!"RAW proofs={proofs.size} distinct={distinctProofs.toArray.size} constants={visited.toArray.size} axioms={names axiomsFound}"
  let checkedType : Name → Elab.Command.CommandElabM Expr := fun (n : Name) => do
    let some (.thmInfo v) := env.checked.get.find? n | throwError "Missing theorem {n}"
    return v.type
  let paperRoot := `ArXivV3.Paper.theorem_1_1_pages
  let printedRoot := `RVP.theorem_1_1
  let p ← checkedType paperRoot
  let q ← checkedType printedRoot
  for n in [`ArXivV3.Paper.theorem_1_1,`ArXivV3.Paper.theorem_1_1_archive,
      `ArXivV3.Paper.theorem_1_1_both_mollified, `ArXivV3.Paper.theorem_1_1_action] do
    unless (← checkedType n) == p do throwError "Compact statement differs at {n}"
  let bridge ← checkedType `RVP.printed_iff
  let archived ← checkedType `RVP.manuscript_iff
  unless bridge.isAppOfArity ``Iff 2 && archived.isAppOfArity ``Iff 2 do
    throwError "Missing equivalence"
  unless bridge.getAppArgs[0]! == q && archived.getAppArgs[0]! == q do
    throwError "The public statement differs from the equivalences"
  let .ok true := Lean.Kernel.isDefEq env {} bridge.getAppArgs[1]! p
    | throwError "Incorrect compact target"
  let originalType ← checkedType `HFM.Revised.theorem_1_1_manuscript
  let .ok true := Lean.Kernel.isDefEq env {} archived.getAppArgs[1]! originalType
    | throwError "Incorrect HFM target"
  logInfo "PASS both equivalences relate the actual checked theorem types"
  for root in [`RVP.printed_iff, `RVP.manuscript_iff] do
    let (seen,_,miss) := traceGraph env #[root]
    unless miss.isEmpty do throwError "Unresolved constant under {root}"
    for n in [printedRoot, paperRoot, `ArXivV3.Paper.theorem_1_1, `ArXivV3.Paper.theorem_1_1_archive,
        `ArXivV3.Paper.theorem_1_1_both_mollified, `ArXivV3.Paper.theorem_1_1_action,
        `HFM.theorem_1_1, `HFM.Revised.theorem_1_1, `HFM.Revised.theorem_1_1_manuscript] do
      if seen.contains n then throwError "Equivalence {root} uses global theorem {n}"
  logInfo "PASS equivalences avoid the named global theorems"
  let (types, _, unknown) := traceGraph env q.getUsedConstants
  unless unknown.isEmpty do throwError "Unresolved constant in type"
  for n in names types do
    if project.contains n || (`RVP).isPrefixOf n || (`ArXivV3).isPrefixOf n then
      throwError "Unexpected local constant {n} in the expanded type"
  logInfo m!"PASS five identical compact statements"
  logInfo m!"PASS expanded type contains 0 project constants among {types.toArray.size} checked constants"
  for (l,r) in [(`ArXivV3.Details.eq_5_15,`ArXivV3.Page41.eq_5_15),
                (`HFM.Revised.Numbered.proposition_5_5,`ArXivV3.Page41.proposition_5_5),
                (`HFM.Revised.Numbered.lemma_6_3_coefficients,`HFM.Revised.Page45.coefficients),
                (`HFM.Revised.Numbered.lemma_6_3,`HFM.Revised.Page45.lemma_6_3),
                (`HFM.Revised.Numbered.proposition_6_4,`HFM.Revised.Page45.proposition_6_4),
                (`HFM.Revised.V3Local.Submission.eq_6_31,`HFM.Revised.Page45.eq_6_31),
                (`HFM.Revised.V3Chain.bounded_Q_of_finite_mass,`HFM.Revised.Page45.bounded_Q_of_finite_mass),
                (`HFM.Revised.V3Page44.nr_global,`HFM.Revised.Page45.nr_global)] do
    let a ← checkedType l
    let b ← checkedType r
    unless a == b do throwError "Different types: {l} and {r}"
    logInfo m!"PASS identical types for {l} and {r}"
  let core := (bothSteps ++ continuation ++ chain ++ massSteps ++ [
    `HFM.Revised.Page45.impulse, `HFM.Revised.Page45.bounded_Q_of_finite_mass]).eraseDups
  let banned := avoidNR.eraseDups
  let tests : List (Name × List Name × List Name) := [
    (`ArXivV3.Page41.proposition_5_5,chain,banned),
    (`HFM.Revised.Page45.lemma_6_3,massSteps,banned),
    (`HFM.Revised.Page45.proposition_6_4,`HFM.Revised.Page45.impulse :: massSteps,banned),
    (`HFM.Revised.Page45.bounded_Q_of_finite_mass,`HFM.Revised.Page45.impulse :: massSteps,banned),
    (`HFM.Revised.Page45.eq_6_31,[`HFM.Revised.Page45.proposition_6_4,
      `HFM.Revised.V3Local.Exterior.lemma_6_5] ++ massSteps,banned),
    (paperRoot,core,banned),
    (printedRoot, [paperRoot, `RVP.printed_iff, `RVP.candidate_iff,
      `RVP.Coordinates.target_iff, `RVP.Coordinates.data_iff, `RVP.Coordinates.slab_iff,
      `RVP.Coordinates.volume_join, `RVP.Coordinates.volume_split,
      `RVP.Coordinates.gradient_split, `RVP.Coordinates.exact_normSum] ++ core, banned)]
  for (n,required,banned) in tests do
    let (seen, axs, miss) := traceGraph env #[n]
    unless miss.isEmpty do throwError "Missing under {n}: {names miss}"
    for x in names axs do
      unless standard x do throwError "Unexpected axiom {x} in {n}"
    let (values, _, unresolved) := traceGraph env #[n] (some (project.insert n)) true
    unless unresolved.isEmpty do throwError "Missing in proof graph of {n}"
    for x in required do
      unless values.contains x do throwError "Missing body dependency {x} from {n}"
      unless seen.contains x do throwError "Missing dependency {x} from {n}"
    for x in banned do
      unless (env.checked.get.find? x).isSome do throwError "Unknown name in exclusions: {x}"
      if seen.contains x then throwError "Forbidden dependency {x} in {n}"
    let pc := (names seen).filter fun x => project.contains x
    logInfo m!"PASS {n} constants={seen.toArray.size} imported-project={pc.size} body-reachable={values.toArray.size} positive={required.length} exclusions={banned.length} axioms={names axs}"

  logInfo "PASS RVP.theorem_1_1 verified for arXiv:2611.01004v3"

end RVPVerification
