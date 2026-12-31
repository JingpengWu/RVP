import HFM.Framework.DerivativeMajorantInterfaces
import HFM.Framework.ContinuationInterfaces
import HFM.Framework.MainAuxInterfaces
import HFM.Framework.Main

#print axioms HFM.theorem_1_1
#print axioms HFM.Evolution.proposition_2_1
#print axioms HFM.Static.lemma_3_1
#print axioms HFM.Static.lemma_3_2
#print axioms HFM.Static.lemma_3_3
#print axioms HFM.Static.lemma_3_4
#print axioms HFM.Static.proposition_3_5
#print axioms HFM.Static.proposition_3_5_lower
#print axioms HFM.Static.lemma_3_6
#print axioms HFM.Static.lemma_3_7
#print axioms HFM.Static.lemma_3_7_field
#print axioms HFM.Evolution.lemma_4_1
#print axioms HFM.Evolution.lemma_4_2
#print axioms HFM.Evolution.lemma_4_3
#print axioms HFM.Evolution.Remaining.lemma_4_4
#print axioms HFM.Evolution.Remaining.lemma_4_5
#print axioms HFM.Evolution.Remaining.lemma_4_6
#print axioms HFM.Evolution.Remaining.lemma_4_7
#print axioms HFM.Evolution.proposition_4_8
#print axioms HFM.Evolution.lemma_5_1
#print axioms HFM.Evolution.lemma_5_2_decomposition
#print axioms HFM.Evolution.lemma_5_2_truncation
#print axioms HFM.Evolution.Remaining.lemma_5_2_estimates
#print axioms HFM.Evolution.Remaining.lemma_5_2_transport
#print axioms HFM.Evolution.WeakTransport.lemma_5_2_weak_kinetic_transport
#print axioms HFM.Evolution.lemma_5_3
#print axioms HFM.Evolution.proposition_5_4
#print axioms HFM.Evolution.proposition_6_1
#print axioms HFM.Evolution.Remaining.lemma_6_2
#print axioms HFM.Evolution.Remaining.lemma_6_3_impulse
#print axioms HFM.Evolution.Remaining.lemma_6_3_momentum_bound
#print axioms HFM.Evolution.Remaining.lemma_6_4
#print axioms HFM.MainChain.maximal_trajectory_exists
#print axioms HFM.MainChain.local_restrict
#print axioms HFM.MainChain.global_restrict
#print axioms HFM.MainChain.finite_lifespan_unbounded_increment
#print axioms HFM.MainChain.reciprocal_log_dyadic_diverges
#print axioms HFM.MainChain.telescope_time_gaps
#print axioms HFM.MainChain.dyadic_gap_contradiction
#print axioms HFM.MainChain.rel_crossings_extract
#print axioms HFM.MainChain.nr_crossings_extract
#print axioms HFM.MainChain.rel_characteristic_variation
#print axioms HFM.MainChain.nr_characteristic_variation
#print axioms HFM.MainChain.rel_crossings_time_gap
#print axioms HFM.MainChain.relativistic_no_finite_lifespan
#print axioms HFM.MainChain.finite_mass_full_active
#print axioms HFM.MainChain.nr_crossings_time_gap
#print axioms HFM.MainChain.nr_finite_mass_no_finite_lifespan
#print axioms HFM.MainChain.nr_finite_mass_finite_horizon_exists
#print axioms HFM.MainChain.cutoff_exists
#print axioms HFM.MainChain.cutoff_admissible
#print axioms HFM.MainChain.cutoff_initial_weak_C1
#print axioms HFM.MainChain.cutoff_family_exists
#print axioms HFM.MainChain.cutoff_uniform_momentum
#print axioms HFM.MainChain.cutoff_original_weight_control
#print axioms HFM.MainChain.cutoff_convergence
#print axioms HFM.MainChain.cutoff_limit_identification
#print axioms HFM.MainChain.nr_finite_horizon_exists
#print axioms HFM.MainChain.relativistic_finite_horizon_exists
#print axioms HFM.MainChain.integer_horizon_exists
#print axioms HFM.MainChain.paste_agrees
#print axioms HFM.MainChain.local_cover_global
#print axioms HFM.MainChain.coherent_pasting
#print axioms HFM.MainChain.global_uniqueness
#print axioms HFM.MainChain.nr_finite_mass_global

run_elab do
  let env ← Lean.getEnv
  for n in #[`HFM.Evolution.fixed_label_integral_transport, `HFM.Evolution.lemma_4_1, `HFM.Evolution.lemma_4_2, `HFM.Evolution.lemma_4_3, `HFM.Evolution.Remaining.lemma_4_4, `HFM.Evolution.Remaining.lemma_4_5, `HFM.Evolution.Remaining.lemma_4_6, `HFM.Evolution.Remaining.lemma_4_7, `HFM.Evolution.proposition_4_8, `HFM.Evolution.lemma_5_1, `HFM.Evolution.lemma_5_2_decomposition, `HFM.Evolution.lemma_5_3, `HFM.Evolution.proposition_5_4, `HFM.Evolution.lemma_5_2_truncation, `HFM.Evolution.Remaining.lemma_5_2_estimates, `HFM.Evolution.Remaining.lemma_5_2_transport, `HFM.Evolution.Remaining.finite_cutoff_integrability, `HFM.Evolution.Remaining.lemma_6_2, `HFM.Evolution.Remaining.lemma_6_3_impulse, `HFM.Evolution.Remaining.lemma_6_3_momentum_bound, `HFM.Evolution.Remaining.lemma_6_4, `HFM.Evolution.Remaining.mass_action_integrability, `HFM.Evolution.proposition_2_1, `HFM.Evolution.proposition_6_1, `HFM.Evolution.local_existence_uniqueness, `HFM.Evolution.classical_characteristics, `HFM.theorem_1_1, `HFM.MainChain.maximal_trajectory_exists, `HFM.MainChain.local_restrict, `HFM.MainChain.global_restrict, `HFM.MainChain.finite_lifespan_unbounded_increment, `HFM.MainChain.reciprocal_log_dyadic_diverges, `HFM.MainChain.telescope_time_gaps, `HFM.MainChain.dyadic_gap_contradiction, `HFM.MainChain.rel_crossings_extract, `HFM.MainChain.nr_crossings_extract, `HFM.MainChain.rel_characteristic_variation, `HFM.MainChain.nr_characteristic_variation, `HFM.MainChain.rel_crossings_time_gap, `HFM.MainChain.relativistic_no_finite_lifespan, `HFM.MainChain.finite_mass_full_active, `HFM.MainChain.nr_crossings_time_gap, `HFM.MainChain.nr_finite_mass_no_finite_lifespan, `HFM.MainChain.nr_finite_mass_finite_horizon_exists, `HFM.MainChain.cutoff_exists, `HFM.MainChain.cutoff_admissible, `HFM.MainChain.cutoff_initial_weak_C1, `HFM.MainChain.cutoff_family_exists, `HFM.MainChain.cutoff_uniform_momentum, `HFM.MainChain.cutoff_original_weight_control, `HFM.MainChain.cutoff_convergence, `HFM.MainChain.cutoff_limit_identification, `HFM.MainChain.nr_finite_horizon_exists, `HFM.MainChain.relativistic_finite_horizon_exists, `HFM.MainChain.integer_horizon_exists, `HFM.MainChain.paste_agrees, `HFM.MainChain.local_cover_global, `HFM.MainChain.coherent_pasting, `HFM.MainChain.global_uniqueness, `HFM.MainChain.nr_finite_mass_global, `HFM.Static.lemma_3_1, `HFM.Static.lemma_3_2, `HFM.Static.lemma_3_3, `HFM.Static.lemma_3_4, `HFM.Static.finite_energy_representatives, `HFM.Static.proposition_3_5, `HFM.Static.proposition_3_5_lower, `HFM.Static.lemma_3_6, `HFM.Static.lemma_3_7_field, `HFM.Static.lemma_3_7, `HFM.Static.polynomial_log_tail_integrable, `HFM.Static.shifted_tail_bound, `HFM.Static.polynomial_spatial_integrable, `HFM.Static.local_inverse_power_integrable, `HFM.Static.density_extended_bridge, `HFM.Evolution.WeakTransport.lemma_5_2_weak_kinetic_transport, `HFM.MainChain.increment, `HFM.MainChain.MaximalTrajectory, `HFM.MainChain.dyadicLevel, `HFM.MainChain.CrossingTimes, `HFM.MainChain.RelCrossings, `HFM.MainChain.NRCrossings, `HFM.MainChain.CutoffFamily, `HFM.MainChain.OriginalSlabControl, `HFM.MainChain.weakTransportedWeight, `HFM.MainChain.transportedLimit, `HFM.MainChain.CutoffConvergence, `HFM.MainChain.chosenHorizon, `HFM.MainChain.paste] do
    let some ci := env.find? n | throwError "missing declaration {n}"
    let projectRefs := fun (e : Lean.Expr) => e.getUsedConstants.filter (fun k => k.toString.startsWith "HFM.")
    let ts := projectRefs ci.type
    let vs := (ci.value? (allowOpaque := true)).map projectRefs |>.getD #[]
    let kind := match ci with | .thmInfo _ => "theorem" | .inductInfo _ => "structure_or_inductive" | _ => "definition"
    let j := Lean.Json.mkObj [("name", Lean.toJson n.toString), ("kind", Lean.toJson kind), ("TYPE_refs", Lean.toJson (ts.map Lean.Name.toString)), ("VALUE_refs", Lean.toJson (vs.map Lean.Name.toString))]
    Lean.logInfo ("W4_DIRECT_REFS89 " ++ j.compress)

#print axioms HFM.Static.polynomial_log_tail_integrable
#print axioms HFM.Evolution.characteristics_flow_overlap

#print axioms HFM.Evolution.radial_cutoff_error_firstOrder_tail
#print axioms HFM.Evolution.LocalConstruction.relativistic_increment_envelope
#print axioms HFM.Evolution.LocalConstruction.nonrelativistic_increment_envelope
#print axioms HFM.Evolution.LocalConstruction.local_to_shifted

#print axioms HFM.Evolution.LocalConstruction.restart_glue

#print axioms HFM.Evolution.ContinuationAux.fieldGradientSup_measurable_locally_integrable

#print axioms HFM.Static.local_inverse_power_integrable

#print axioms HFM.Static.polynomial_spatial_integrable

#print axioms HFM.Static.shifted_tail_bound

#print axioms HFM.Evolution.local_existence_uniqueness

#print axioms HFM.Evolution.classical_characteristics

#print axioms HFM.Static.density_extended_bridge
#print axioms HFM.MainChain.cutoff_limit_characteristic_ODE

#print axioms HFM.MainChain.cutoff_limit_original_firstOrder

#print axioms HFM.Evolution.fixed_label_integral_transport

#print axioms HFM.Static.finite_energy_representatives

#print axioms HFM.MainChain.varying_data_interval_source_bound
