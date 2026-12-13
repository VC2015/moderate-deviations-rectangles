import ModerateDeviations
import ModerateDeviationsV2
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Endpoints for the December 12, 2026 revision. Each group gives the printed
statement or passage whose component theorems are checked together. -/

set_option maxHeartbeats 0

set_option maxRecDepth 100000
open Lean Elab Command in
run_cmd do
  let groups : Array (String × Array Name) := #[
    ("Lemma 2.1", #[
      ``ModerateDeviations.root_floor]),
    ("Theorem 2.2", #[
      ``ModerateDeviations.V2.boundedOrdinary_relative]),
    ("Theorem 2.3", #[
      ``ModerateDeviations.V2.boundedSelfNormalized_relative]),
    ("Corollary 2.4", #[
      ``ModerateDeviations.boundedMaximum_relative,
      ``ModerateDeviations.eventually_boundedMaximum_relative]),
    ("Theorem 2.5", #[
      ``ModerateDeviations.V2.orliczOrdinary_relative,
      ``ModerateDeviations.V2.orliczSelfNormalized_relative]),
    ("Corollary 2.6", #[
      ``ModerateDeviations.orliczOrdinary_relative_oneSidedGap,
      ``ModerateDeviations.orliczSelfNormalized_relative_oneSidedGap,
      ``ModerateDeviations.orliczOrdinaryMaximum_relative,
      ``ModerateDeviations.orliczSelfNormalizedMaximum_relative,
      ``ModerateDeviations.eventually_orliczMaximum_relative_le]),
    ("Theorem 2.7", #[
      ``ModerateDeviations.V2.finiteEnvelope_relative,
      ``ModerateDeviations.V2.finiteEnvelope_maximum_relative,
      ``ModerateDeviations.V2.eventually_finiteEnvelope_relative_of_momentRoot,
      ``ModerateDeviations.V2.eventually_finiteEnvelope_maximum_relative_of_momentRoot]),
    ("Theorem 2.8", #[
      ``ModerateDeviations.heterogeneousSingleGap_relative,
      ``ModerateDeviations.eventually_heterogeneousSingleGap_rectangle_relative,
      ``ModerateDeviations.eventually_heterogeneousSingleGap_maximum_relative,
      ``ModerateDeviations.eventually_heterogeneousSingleGap_maximum_relative_of_higher_moment,
      ``ModerateDeviations.eventually_heterogeneousGrouped_rectangle_relative,
      ``ModerateDeviations.eventually_heterogeneousGrouped_maximum_relative]),
    ("Corollary 2.9", #[
      ``ModerateDeviations.finiteEnvelopeGap_maximum_relative,
      ``ModerateDeviations.eventually_finiteEnvelopeGap_maximum_relative]),
    ("Lemma 2.10", #[
      ``ModerateDeviations.gaussianRectangleHazard]),
    ("Theorem 2.12", #[
      ``ModerateDeviations.transitionRectangleTheorem_proved,
      ``ModerateDeviations.transitionRectangle_relative_at_transition]),
    ("Corollary 2.13", #[
      ``ModerateDeviations.transitionMaximum_relative,
      ``ModerateDeviations.transitionMaximum_littleO_iff_momentDimension,
      ``ModerateDeviations.eventually_transitionMaximum_relative]),
    ("Theorem 3.1", #[
      ``ModerateDeviations.Observations.intrinsicMultiplier_relative_tail]),
    ("Theorem 3.2", #[
      ``ModerateDeviations.V2.boundedMultiplier_bridge_paper_rate,
      ``ModerateDeviations.V2.finiteEnvelopeMultiplier_bridge_paper_rate,
      ``ModerateDeviations.V2.eventually_boundedMultiplier_bridge_relative,
      ``ModerateDeviations.V2.eventually_boundedMultiplier_bridge_sampling_relative,
      ``ModerateDeviations.V2.eventually_finiteEnvelopeMultiplier_bridge_relative,
      ``ModerateDeviations.V2.eventually_finiteEnvelopeMultiplier_bridge_sampling_relative]),
    ("Theorem 3.3", #[
      ``ModerateDeviations.V2.eventually_orliczMultiplier_relative]),
    ("Theorem 3.4", #[
      ``ModerateDeviations.eventually_bounded_same_sample_relative_real_quantile_of_entrywise,
      ``ModerateDeviations.eventually_bounded_same_sample_relative_real_quantile_of_oneSidedGap,
      ``ModerateDeviations.V2.eventually_subWeibullContrast_same_sample_relative_real_quantile]),
    ("Corollary 3.6", #[
      ``ModerateDeviations.boundedMultiplierMaximum_relative_oneSidedGap,
      ``ModerateDeviations.eventually_boundedMultiplierMaximum_relative_oneSidedGap]),
    ("Corollary 4.1", #[
      ``ModerateDeviations.observations_faceObservationArray,
      ``ModerateDeviations.ordinaryExitProbability_faceObservationArray,
      ``ModerateDeviations.selfNormalizedSum_faceObservationArray,
      ``ModerateDeviations.gaussianExitProbability_faceObservationArray,
      ``ModerateDeviations.V2.boundedOrdinary_relative_polyhedron,
      ``ModerateDeviations.V2.boundedSelfNormalized_relative_polyhedron,
      ``ModerateDeviations.boundedOrdinary_relative_polyhedron_of_oneSidedGap,
      ``ModerateDeviations.boundedSelfNormalized_relative_polyhedron_of_oneSidedGap,
      ``ModerateDeviations.V2.orliczOrdinary_relative_polyhedron,
      ``ModerateDeviations.V2.orliczSelfNormalized_relative_polyhedron,
      ``ModerateDeviations.orliczOrdinary_relative_polyhedron_of_oneSidedGap,
      ``ModerateDeviations.orliczSelfNormalized_relative_polyhedron_of_oneSidedGap,
      ``ModerateDeviations.V2.finiteEnvelope_relative_polyhedron,
      ``ModerateDeviations.heterogeneousSingleGap_relative,
      ``ModerateDeviations.Observations.intrinsicMultiplier_relative_tail,
      ``ModerateDeviations.V2.boundedMultiplier_bridge_paper_rate,
      ``ModerateDeviations.V2.finiteEnvelopeMultiplier_bridge_paper_rate,
      ``ModerateDeviations.V2.eventually_orliczMultiplier_relative]),
    ("Proposition B.1", #[
      ``ModerateDeviations.Observations.boundedMultiplier_relative_oneSidedGap]),
    ("Lemma D.1", #[
      ``ModerateDeviations.localFace_relative_first_second_third,
      ``ModerateDeviations.localFace_signedExit_firstDifference_le_singular,
      ``ModerateDeviations.localFace_signedExit_firstSecond_le_singular,
      ``ModerateDeviations.localFace_signedExit_mixedCube_le_singular,
      ``ModerateDeviations.localFace_signedExit_taylor_le_singular]),
    ("Lemma D.2", #[
      ``ModerateDeviations.transitionMultiplicativeReplacement_of_coordinate_derivatives,
      ``ModerateDeviations.gaussianLogExpectation_comparison_of_coordinate_sums]),
    ("Simplified cutoffs and rates", #[
      ``ModerateDeviations.V2.sharp_cutoffs,
      ``ModerateDeviations.V2.boundedBridgeRate_eq,
      ``ModerateDeviations.V2.finiteEnvelopeBridgeRate_eq]),
    ("Table 1 and third-moment cancellation", #[
      ``ModerateDeviations.V2.eventually_bounded_rectangle_relative,
      ``ModerateDeviations.V2.eventually_orliczRectangle_relative,
      ``ModerateDeviations.V2.transitionTable_bounded_rectangle_rates,
      ``ModerateDeviations.V2.transitionTable_orlicz_rates,
      ``ModerateDeviations.V2.transitionTable_uniformEnvelope_rates,
      ``ModerateDeviations.transitionTable_marginalMoment_rate,
      ``ModerateDeviations.transitionTable_averagedEnvelope_rates,
      ``ModerateDeviations.eventually_transitionRectangle_relative_of_tableRange,
      ``ModerateDeviations.transitionTable_averagedEnvelope_maximum_cutoff,
      ``ModerateDeviations.boundedOrdinary_additive_of_zeroAggregateThird]),
    ("Remarks 2.11 and 3.5, Appendices C.2 and D.5–D.6", #[
      ``ModerateDeviations.activationSharpness_sampling_ratio_tendsto,
      ``ModerateDeviations.tendsto_sharpnessFiniteMomentGaussian_survival_ratio,
      ``ModerateDeviations.activationSharpness_centeredMultiplierTail_ratio_tendsto,
      ``ModerateDeviations.exists_scalarShock_critical_maximum_failure,
      ``ModerateDeviations.sharedAmplitude_constructed_firstOrder,
      ``ModerateDeviations.sharedAmplitude_constructed_boundary,
      ``ModerateDeviations.antipodalPrinted_vanishing_relative_error_limit,
      ``ModerateDeviations.antipodalPrinted_fixed_relative_error_limit,
      ``ModerateDeviations.split_sample_multiplier_maximum_probability_bounds]),
    ("Comparison estimates in Appendices D.3 and E", #[
      ``ModerateDeviations.transitionClippedComparison_general_proved,
      ``ModerateDeviations.transition_gaussian_band_covariance_variable_of_general_variance_bounds,
      ``ModerateDeviations.empiricalClassDiscrepancy_mixture_transfer_exists,
      ``ModerateDeviations.integral_empiricalClassDiscrepancy_mixture_le_exists]),
    ("Nested rectangles in Section 3.3 and zero denominators in Appendix C.1", #[
      ``ModerateDeviations.flat_tail_at_lower_bracket,
      ``ModerateDeviations.positive_quantile_bracket_of_relative_errors_with_slack,
      ``ModerateDeviations.same_sample_relative_size_of_slack_brackets,
      ``ModerateDeviations.appended_selfNormalized_sq_le]),
    ("Remark 4.2 on decreasing polyhedra", #[
      ``ModerateDeviations.exists_decreasing_supportingPolyhedra,
      ``ModerateDeviations.relativeExitError_of_decreasing,
      ``ModerateDeviations.conditional_relativeExitError_of_decreasing,
      ``ModerateDeviations.standardized_face_displacement_le]),
    ("Applications in Sections 5.1–5.5", #[
      ``ModerateDeviations.eventually_bounded_student_intervals_relative,
      ``ModerateDeviations.eventually_bounded_student_penalty_and_intervals_relative_of_oneSidedGap,
      ``ModerateDeviations.V2.eventually_subWeibullContrast_student_penalty_and_intervals_relative,
      ``ModerateDeviations.student_nullSubset_size_le,
      ``ModerateDeviations.outerFamily_error_le_of_relative_size,
      ``ModerateDeviations.selectedFamily_error_le,
      ``ModerateDeviations.studentGroupPValue_relative_of_same_sample_brackets,
      ``ModerateDeviations.expectedFalseDiscoveries_eq_sum,
      ``ModerateDeviations.bhFDR_le,
      ``ModerateDeviations.falseDiscoveryCount_le,
      ``ModerateDeviations.falseDiscoveryProportion_le,
      ``ModerateDeviations.eventually_bounded_student_penalty_relative_real_quantile,
      ``ModerateDeviations.eventually_student_bonferroni_penalty])
  ]
  let strengthened := #["Theorem 2.2", "Theorem 2.3", "Theorem 2.5", "Theorem 2.7", "Theorem 3.2", "Theorem 3.3", "Theorem 3.4"]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut declarations := #[]
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`ModerateDeviationsV2).isPrefixOf mod && mod != `ModerateDeviationsV2 then
      modules := modules + 1
      declarations := declarations ++ data.constNames
  if modules != 38 || declarations.isEmpty then
    throwError "Expected 38 nonempty v2 modules in this release, found {modules} modules"
  let (_, allV2) := ((declarations.forM Lean.CollectAxioms.collect).run env).run {}
  for ax in allV2.axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom in the v2 modules: {ax}"
  logInfo m!"All {declarations.size} declarations from {modules} v2 modules checked. Axioms {allV2.axioms}"
  for (label, targets) in groups do
    for target in targets do
      unless (← getConstInfo target).isTheorem do
        throwError "{label}: expected a theorem at {target}"
    let (_, state) := ((targets.forM Lean.CollectAxioms.collect).run env).run {}
    for ax in state.axioms do
      unless allowed.contains ax do
        throwError "{label}: unexpected transitive axiom {ax}"
    if strengthened.contains label then
      for target in targets do
        if label == "Theorem 3.4" && target != ``ModerateDeviations.V2.eventually_subWeibullContrast_same_sample_relative_real_quantile then continue
        let (_, deps) := ((Lean.CollectAxioms.collect target).run env).run {}
        for needed in #[``ModerateDeviations.V2.boundedOrdinary_rectangleDistance,
                        ``SharpV9.corollary_one] do
          unless deps.visited.contains needed do
            throwError "{label}: {target} lacks {needed}"
        logInfo m!"CLT dependency checked for {target}"
    logInfo m!"{label}: {targets.size} theorem(s) checked. Axioms {state.axioms}"
