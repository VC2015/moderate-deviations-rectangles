import ModerateDeviations.Root
import ModerateDeviations.Replication
import ModerateDeviations.RelativeExit
import ModerateDeviations.Quantiles
import ModerateDeviations.Bridge
import ModerateDeviations.OppositePairs
import ModerateDeviations.Hazard
import ModerateDeviations.Sharpness
import ModerateDeviations.FiniteMoment
import ModerateDeviations.Geometry
import ModerateDeviations.Student
import ModerateDeviations.OneSidedSmoothing
import ModerateDeviations.Multipliers
import ModerateDeviations.GaussianWidth
import ModerateDeviations.FixedGapRelative
import ModerateDeviations.TwoSidedRelative
import ModerateDeviations.PolyhedralModel
import ModerateDeviations.SignedContrastRelative
import ModerateDeviations.HeterogeneousTaylor
import ModerateDeviations.RangeRates
import ModerateDeviations.BoundedPolyhedra
import ModerateDeviations.HeterogeneousRemainder
import ModerateDeviations.HazardPath
import ModerateDeviations.InferenceBounds
import ModerateDeviations.SameSampleCalibration
import ModerateDeviations.StudentTransform
import ModerateDeviations.StudentZeroVariance
import ModerateDeviations.PsiOneRelative
import ModerateDeviations.HeterogeneousScore
import ModerateDeviations.MaximumSlepian
import ModerateDeviations.MaximumAsymptotic
import ModerateDeviations.HazardSingular
import ModerateDeviations.CoordinateNet
import ModerateDeviations.PolyhedralLimits
import Lean.Util.CollectAxioms
import Lean.Elab.Command

set_option maxHeartbeats 0
set_option pp.all true

open Lean Elab Command in
run_cmd do
  let targets := #[
    ``ModerateDeviations.root,
    ``ModerateDeviations.replicationCount_pos,
    ``ModerateDeviations.replicationCount_le_inv,
    ``ModerateDeviations.relative_exit_of_copy_comparison,
    ``ModerateDeviations.copy_survival_probability,
    ``ModerateDeviations.iIndepFun_copy_eval,
    ``ModerateDeviations.covarianceMatrix_copy,
    ``ModerateDeviations.oneSidedGap_blockDiagonal,
    ``ModerateDeviations.same_sample_size_bound,
    ``ModerateDeviations.relative_exception_at_vanishing_level,
    ``ModerateDeviations.quantile_bracket_of_strict_tail,
    ``ModerateDeviations.quantile_bracket_of_strict_lower,
    ``ModerateDeviations.positive_quantile_bracket_of_relative_errors_with_slack,
    ``ModerateDeviations.same_sample_event_probability_bounds,
    ``ModerateDeviations.bridge_relative_of_power_moments,
    ``ModerateDeviations.nearly_opposite_symmetric,
    ``ModerateDeviations.nearly_opposite_irreflexive,
    ``ModerateDeviations.nearly_opposite_partner_unique,
    ``ModerateDeviations.unit_vector_eq_neg_of_inner_eq_neg_one,
    ``ModerateDeviations.hazard_path_exp_bound,
    ``ModerateDeviations.activation_sum_squares,
    ``ModerateDeviations.appended_selfNormalized_sq_le,
    ``ModerateDeviations.standardizeFaces_preimage_faceRectangle,
    ``ModerateDeviations.standardizeFaces_normalized_sum,
    ``ModerateDeviations.standardized_face_exit_mass,
    ``ModerateDeviations.standardized_face_relative_exit_error,
    ``ModerateDeviations.columnSelfNormalized_mul_pos,
    ``ModerateDeviations.falseDiscoveryCount_le,
    ``ModerateDeviations.falseDiscoveryProportion_le,
    ``ModerateDeviations.centered_sample_sum_squares,
    ``ModerateDeviations.column_sample_variance_identity,
    ``ModerateDeviations.column_sample_variance_ratio_identity,
    ``ModerateDeviations.oneSided_smoother_split,
    ``ModerateDeviations.oneSided_covariance_contraction,
    ``ModerateDeviations.multiplierDraw_apply,
    ``ModerateDeviations.multiplierDraw_eq_zero_of_denominator_eq_zero,
    ``ModerateDeviations.measurable_multiplierDraw,
    ``ModerateDeviations.multiplierLaw_centered,
    ``ModerateDeviations.multiplierLaw_covariance,
    ``ModerateDeviations.multiplierKernel_joint_probability,
    ``ModerateDeviations.multiplierReplicateLaw_eq_pi,
    ``ModerateDeviations.gaussianWidth_le_of_block_increments,
    ``ModerateDeviations.ClosedRectangle.exists_carrier_eq_shiftedRect,
    ``ModerateDeviations.boundedOrdinary_relative,
    ``ModerateDeviations.boundedSelfNormalized_relative,
    ``ModerateDeviations.oneSided_bounded_rectangleDistance,
    ``ModerateDeviations.fixedGapAdditiveInput_proved,
    ``ModerateDeviations.boundedOrdinary_relative_of_oneSidedGap,
    ``ModerateDeviations.boundedSelfNormalized_relative_of_oneSidedGap,
    ``ModerateDeviations.boundedOrdinary_relative_twoSidedGap,
    ``ModerateDeviations.boundedSelfNormalized_relative_twoSidedGap,
    ``ModerateDeviations.signedContrast_relative_of_additive,
    ``ModerateDeviations.signedContrast_multiplier_relative_of_additive,
    ``ModerateDeviations.observations_faceObservationArray,
    ``ModerateDeviations.gaussianTarget_faceObservationArray,
    ``ModerateDeviations.selfNormalizedSum_faceObservationArray,
    ``ModerateDeviations.ordinaryExitProbability_faceObservationArray,
    ``ModerateDeviations.gaussianExitProbability_faceObservationArray,
    ``ModerateDeviations.hasDerivAt_addObservationRatio_zero,
    ``ModerateDeviations.hasDerivAt_deriv_addObservationRatio_zero,
    ``ModerateDeviations.Observations.integral_retained_quadraticTaylor_eq_rowGaussian,
    ``ModerateDeviations.boundedRelativeRate_tendsto_zero,
    ``ModerateDeviations.boundedOrdinary_relative_polyhedron,
    ``ModerateDeviations.boundedSelfNormalized_relative_polyhedron,
    ``ModerateDeviations.boundedOrdinary_relative_polyhedron_of_oneSidedGap,
    ``ModerateDeviations.boundedSelfNormalized_relative_polyhedron_of_oneSidedGap,
    ``ModerateDeviations.weighted_quadratic_expansion_bounds,
    ``ModerateDeviations.weighted_expansion_stays_positive,
    ``ModerateDeviations.gaussianExitFaceSum_le_gaussianFaceExit,
    ``ModerateDeviations.gaussianFaceExit_le_exp_mul_of_hazardBudget,
    ``ModerateDeviations.outerFamily_error_le_of_relative_size,
    ``ModerateDeviations.selectedFamily_error_le,
    ``ModerateDeviations.pvalue_le_relative_error_of_strict_brackets,
    ``ModerateDeviations.same_sample_relative_size_of_slack_brackets,
    ``ModerateDeviations.columnStudent_eq_transform,
    ``ModerateDeviations.studentTransform_neg,
    ``ModerateDeviations.studentTransform_sqrt,
    ``ModerateDeviations.studentTransform_inverse,
    ``ModerateDeviations.studentTransform_strictMonoOn,
    ``ModerateDeviations.columnRatioAbout_sq_le,
    ``ModerateDeviations.columnStudent_cutoff_lt_iff,
    ``ModerateDeviations.columnStudent_abs_cutoff_lt_iff,
    ``ModerateDeviations.columnStudent_reject_iff,
    ``ModerateDeviations.studentInverse_abs_sub_le,
    ``ModerateDeviations.columnSampleVariance_eq_zero_iff,
    ``ModerateDeviations.measure_nonzero_ge_of_second_and_q_moment,
    ``ModerateDeviations.measure_sampleVariance_eq_zero_le_of_pair_differences,
    ``ModerateDeviations.measure_any_sampleVariance_eq_zero_le,
    ``ModerateDeviations.large_pair_second_moment_count,
    ``ModerateDeviations.exp_failure_div_level_le,
    ``ModerateDeviations.observations_of_psi1Norm,
    ``ModerateDeviations.psiOneOrdinary_relative,
    ``ModerateDeviations.replacement_exponential_le,
    ``ModerateDeviations.gaussianOneSidedMaximum_cdf_le_of_covariance,
    ``ModerateDeviations.slepianEquicorrelatedInput_proved,
    ``ModerateDeviations.boundedMaximum_relative,
    ``ModerateDeviations.maximaRate_tendsto_zero,
    ``ModerateDeviations.eventually_boundedMaximum_relative,
    ``ModerateDeviations.tendsto_gaussianFaceExit_padded,
    ``ModerateDeviations.gaussianRectangleHazard,
    ``ModerateDeviations.mem_netPreimageRect_iff,
    ``ModerateDeviations.net_rectangle_sandwich,
    ``ModerateDeviations.exitMass_tendsto_of_decreasing,
    ``ModerateDeviations.eventual_half_level_of_decreasing,
    ``ModerateDeviations.relativeExitError_of_decreasing,
    ``ModerateDeviations.exists_frequent_goodSamples,
    ``ModerateDeviations.conditional_relativeExitError_of_decreasing
  ]
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let (_, axioms) := ((targets.forM Lean.CollectAxioms.collect).run env).run {}
  for name in axioms.axioms do
    unless allowed.contains name do
      throwError "Unexpected axiom in the audited endpoint union: {name}"
  logInfo m!"Transitive endpoint axioms: {axioms.axioms}"
  for target in targets do
    let ci ← getConstInfo target
    let deps := ci.type.getUsedConstants ++
      (ci.value? true |>.map Expr.getUsedConstants |>.getD #[])
    let type ← liftTermElabM do
      let fmt ← Meta.ppExpr ci.type
      pure fmt.pretty
    logInfo m!"{target}\nExpanded type:\n{type}\nDirect dependencies:\n{deps.toList.eraseDups}"
