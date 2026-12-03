# Coverage map data: Medicine

Date: 2 Dec 2026.
Repo: richardsondx/lean-medicine.
Bench: 50 problems, 7 subfields, each problem in exactly one subfield and exactly one set.
Counts: Science in Lean covers 37. Other Lean work covers 0. Neither covers (the gap) 13. Total 50.

Unverified note: Mathlib holds general probability and statistics. No Lean library start for medicine as a domain was found, so general statistics is not counted as medicine coverage.

## Anatomy and physiology (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 1 | Organ systems and their parts | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02, OrganSystem, Organ, systemOf, allSystems, allSystems_count, heart_system, lung_system, kidney_system, brain_system |
| 2 | Blood flow circuit order | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02, Station, bloodCircuit, stationPos, nextStation, circuit_length, circuit_starts_at_right_atrium, lungs_after_right_ventricle, lungs_before_left_side, right_side_before_lungs, circuit_wraps_from_body |
| 3 | Breathing gas exchange gradient | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02, alveolarOxygen, venousOxygen, oxygenGradient, carbonDioxideGradient, oxygen_gradient_value, oxygen_gradient_positive, co2_gradient_value, co2_gradient_positive, oxygen_moves_into_blood, co2_moves_out_of_blood |
| 4 | Kidney filtration balance | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02, netFiltrationPressure, filteredPerDay, reabsorbedPerDay, urinePerDay, net_filtration_pressure_value, net_filtration_pressure_positive, urine_per_day_value, filtration_balance, filtration_fraction_fifth |
| 5 | Heart output from rate and volume | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave2, cardiacOutput, restingHeartRate, restingStrokeVolume, restingCardiacOutput, resting_cardiac_output_value, resting_cardiac_output_positive, cardiac_output_at_100, doubling_rate_doubles_output, zero_rate_zero_output |
| 6 | Nerve conduction to muscle | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave2, NerveStep, nervePathway, nerveStepPos, nextNerveStep, nerve_pathway_length, nerve_pathway_starts_at_cortex, junction_leads_to_muscle, cortex_before_muscle, junction_before_muscle, cord_between_cortex_and_nerve |
| 7 | Bone growth plate order | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave2, GrowthZone, growthPlate, growthZonePos, nextGrowthZone, growth_plate_length, growth_plate_starts_at_resting, proliferative_before_hypertrophic, hypertrophic_before_calcification, ossification_is_last, calcification_leads_to_ossification |

## Homeostasis and pathology (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 8 | Blood glucose feedback loop | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave2, GlucoseState, GlucoseHormone, hormoneFor, correctedState, glucoseAfterInsulin, glucoseAfterGlucagon, high_triggers_insulin, low_triggers_glucagon, normal_triggers_no_hormone, insulin_and_glucagon_differ, feedback_restores_high, feedback_restores_low, feedback_always_normal, insulin_lowers_glucose, glucagon_raises_glucose |
| 9 | Temperature control loop sign | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave3, TempState, TempEffector, effectorFor, tempCorrection, tempCorrectedState, cold_triggers_shivering, hot_triggers_sweating, cold_correction_positive, hot_correction_negative, temp_corrections_opposite_sign, temp_feedback_always_normal |
| 10 | Blood pressure baroreflex | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave3, PressureState, PressureResponse, responseFor, pressureCorrection, pressureCorrectedState, low_pressure_raises, high_pressure_lowers, low_correction_positive, high_correction_negative, baroreflex_always_normal |
| 11 | Inflammation step order | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave3, InflammationStep, inflammationSteps, inflammationPos, nextInflammationStep, inflammation_length, inflammation_starts_at_vasodilation, vasodilation_before_permeability, migration_before_phagocytosis, resolution_is_last_inflammation, phagocytosis_leads_to_resolution |
| 12 | Cancer growth doubling | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave3, cellsAfterDoublings, no_doubling_keeps_count, one_doubling_doubles, three_doublings_give_eight, ten_doublings_give_1024, doubling_multiplies_by_two, growth_positive_after_doublings |
| 13 | Autoimmune target error | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave4, AntigenSource, ImmuneAction, healthyAction, autoimmuneAction, healthy_tolerates_self, healthy_attacks_foreign, autoimmune_attacks_self, autoimmune_still_attacks_foreign, autoimmune_is_target_error, healthy_has_no_target_error |
| 14 | Tissue repair phases | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave4, RepairPhase, repairPhases, repairPhasePos, nextRepairPhase, repair_phases_length, repair_starts_at_hemostasis, hemostasis_before_inflammation, proliferation_before_remodeling, remodeling_is_last_repair, inflammation_leads_to_proliferation |

## Infection and immunity in care (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 15 | Pathogen growth in a host | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave4, pathogensAfterGenerations, pathogensAfterClearance, no_generation_keeps_count, one_generation_doubles, four_generations_give_sixteen, pathogen_doubling_multiplies_by_two, pathogen_growth_positive, clearance_reduces_pathogens |
| 16 | Fever response curve | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave4, feverNormalTemp, feverSetPoint, feverTempAt, fever_starts_normal, fever_rises_at_one_hour, fever_peaks_at_set_point, fever_peak_above_normal, fever_falls_by_four_hours, fever_returns_to_normal, fever_set_point_raised |
| 17 | Vaccine memory protection | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave5, Exposure, antibodyFor, responseDaysFor, memory_antibody_value, primary_antibody_value, memory_antibody_higher, memory_antibody_ten_times, memory_response_faster, memory_protects_faster_and_stronger |
| 18 | Antibiotic choice by sensitivity test | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave5, Antibiotic, Sensitivity, sensitivityOf, isEffective, chosenAntibiotic, chosen_is_sensitive, penicillin_is_resistant, fluoroquinolone_is_resistant, chosen_antibiotic_effective, resistant_drugs_not_effective, chosen_differs_from_resistant |
| 19 | Sepsis warning score | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave5, sepsisScore, sepsisThreshold, sepsisAlert, exampleSepsisScore, example_sepsis_score_value, example_sepsis_triggers_alert, low_score_no_alert, threshold_score_alerts, below_threshold_no_alert, example_score_above_threshold |
| 20 | Herd protection threshold | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave5, basicReproductionNumber, herdThresholdPercent, effectiveRScaled, immuneNeeded, herd_threshold_value, at_threshold_effective_r_is_one, above_threshold_spread_dies, below_threshold_spread_grows, immune_needed_in_1000, no_coverage_full_spread |
| 21 | Resistance from an incomplete course | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave6, fullCourseDays, survivorsAfterCourse, resistantPercent, courseComplete, full_course_no_survivors, half_course_survivors, incomplete_course_leaves_survivors, complete_course_no_resistance, half_course_resistant_half, no_doses_all_survive, shorter_course_more_resistant, full_course_is_complete, half_course_not_complete |

## Drugs and dose (8)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 22 | Dose response curve form | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave6, doseResponsePercent, ec50DoseMg, saturatingDoseMg, zero_dose_zero_response, ec50_gives_half_response, saturating_dose_full_response, above_saturating_stays_full, response_capped_at_100, dose_response_monotone, response_rises_before_saturation |
| 23 | Drug half-life and clearance | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave6, drugAfterHalfLives, amountCleared, no_half_life_keeps_amount, one_half_life_halves, two_half_lives_quarter, three_half_lives_eighth, four_half_lives_give_50, half_life_step_halves, cleared_after_three_periods, cleared_after_four_periods, nothing_cleared_at_start, amount_falls_each_period |
| 24 | Therapeutic window width | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave6, minEffectiveLevel, maxSafeLevel, therapeuticWidth, inTherapeuticWindow, therapeutic_width_value, therapeutic_width_positive, window_bounds_add_up, level_30_in_window, level_5_below_window, level_60_above_window, window_endpoints_inside, window_is_proper_interval |
| 25 | First pass metabolism share | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave7, oralDoseMg, firstPassMg, afterFirstPass, systemicMg, firstPassPercent, systemicPercent, first_pass_removed_value, systemic_amount_value, first_pass_shares_add_up, first_pass_percent_value, systemic_percent_value, percents_add_to_100, systemic_less_than_oral, no_first_pass_keeps_dose, full_first_pass_leaves_none |
| 26 | Drug interaction adds risk | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave7, riskDrugA, riskDrugB, interactionExtra, combinedRisk, combinedRiskScore, summedRiskScore, combined_risk_value, summed_risk_value, interaction_adds_risk, combined_risk_above_each_drug, combined_risk_is_sum, no_interaction_no_extra, interaction_extra_positive |
| 27 | Weight based dose scaling | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave7, dosePerKgMg, weightBasedDose, child_dose_value, adult_dose_value, zero_weight_zero_dose, doubling_weight_doubles_dose, heavier_gets_at_least_as_much, dose_scales_with_weight |
| 28 | Loading dose from distribution volume | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave7, distributionVolumeL, targetConcentrationMgPerL, loadingDose, exampleLoadingDoseMg, loading_dose_value, loading_dose_is_volume_times_target, doubling_volume_doubles_loading_dose, zero_volume_zero_loading_dose, zero_target_zero_loading_dose, larger_volume_at_least_as_much |
| 29 | Clearance from kidney function | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave8, creatinineClearance, exampleUrineConc, exampleUrineFlow, examplePlasmaConc, exampleClearance, reducedClearanceThreshold, clearanceReduced, example_clearance_value, example_clearance_positive, clearance_with_plasma_one, doubling_flow_doubles_clearance, zero_flow_zero_clearance, higher_plasma_lowers_clearance, normal_clearance_not_reduced, low_clearance_is_reduced |

## Measurement and diagnosis (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 30 | Test outcome counts, the total | Science in Lean covers | richardsondx/lean-medicine, Floor.lean landed file, OutcomeCounts.total, the empty count total proved equal to zero |
| 31 | Sensitivity from outcome counts | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave8, sensitivityPercent, exampleSensitivityPercent, sensitivity_example_value, sensitivity_perfect, sensitivity_zero, sensitivity_at_most_100, sensitivity_positive_when_cases_found, more_missed_lowers_sensitivity, sensitivity_diseased_total |
| 32 | Specificity from outcome counts | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave8, specificityPercent, exampleSpecificityPercent, specificity_example_value, specificity_perfect, specificity_zero, specificity_at_most_100, specificity_positive_when_healthy_cleared, more_false_alarms_lower_specificity, specificity_healthy_total |
| 33 | Predictive value depends on prevalence | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave8, predictiveValuePercent, lowPrevTruePositive, lowPrevFalseNegative, lowPrevTrueNegative, lowPrevFalsePositive, highPrevTruePositive, highPrevFalseNegative, highPrevTrueNegative, highPrevFalsePositive, lowPrevPredictiveValue, highPrevPredictiveValue, low_prev_predictive_value, high_prev_predictive_value, same_test_same_sensitivity, same_test_same_specificity, predictive_value_depends_on_prevalence, predictive_value_at_most_100, low_prev_group_total, high_prev_group_total, prevalence_counts_differ |
| 34 | Reference range central share | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave9, refRangeLowerTailPermille, refRangeUpperTailPermille, centralSharePermille, centralSharePercent, outsideSharePermille, inReferenceRangeCount, central_share_value, central_share_percent_value, reference_tails_symmetric, central_plus_tails_is_whole, outside_share_value, central_share_positive, in_range_in_1000, central_share_above_tails |
| 35 | Blood pressure category order | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave9, BloodPressureCategory, bloodPressureCategories, bloodPressureCategoryPos, nextBloodPressureCategory, bloodPressureCategoryFor, blood_pressure_categories_length, blood_pressure_categories_start_normal, normal_before_elevated, elevated_before_stage1, stage1_before_stage2, stage2_is_last_category, normal_leads_to_elevated, reading_110_is_normal, reading_125_is_elevated, reading_135_is_stage1, reading_150_is_stage2, category_order_rises_with_reading |
| 36 | Imaging contrast timing | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave9, ContrastPhase, contrastPhases, contrastPhasePos, contrastTimeSeconds, nextContrastPhase, contrast_phases_length, contrast_phases_start_at_arterial, arterial_time_value, portal_venous_time_value, delayed_time_value, arterial_before_portal_venous, portal_venous_before_delayed, portal_gap_after_arterial, delayed_gap_after_portal, arterial_leads_to_portal_venous, delayed_is_last_phase |

## Trials and evidence (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 37 | Random allocation balance | Science in Lean covers | richardsondx/lean-medicine, Core.lean file on branch steward/coverage-2026-12-02-wave9, treatmentAllocated, controlAllocated, allocationImbalance, exampleTrialTotal, treatment_allocated_example, control_allocated_example, allocation_balanced_example, allocation_imbalance_zero_example, allocation_counts_add_up, even_total_splits_evenly, even_total_has_zero_imbalance, larger_trial_keeps_balance |
| 38 | Blinding removes a bias path | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 39 | Sample size for an effect | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 40 | Confidence interval width rule | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 41 | Limits of the p value | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 42 | Survival curve step form | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 43 | Number needed to treat | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |

## Populations and prevention (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 44 | Incidence and prevalence counts | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 45 | Screening lead time bias | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 46 | Risk ratio from a two-by-two table | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 47 | Vaccine coverage threshold | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 48 | Nutrition deficiency signs | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 49 | Genetic disease risk from parents | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 50 | Prevention cost per case avoided | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |

## Counting rule

Rule: ours means a landed Science in Lean library states the bench task or a recorded schema form of that bench task's class. Other Lean means a named Lean project outside Science in Lean holds a library start for that bench domain. Neither means the rest. Each problem sits in exactly one set. Source: the bench is defined by Science in Lean for this field, from COVERAGE-MEDICINE.md and standard textbook structure, 2 Dec 2026. There is no OpenRSI bench for this field, and no external bench is implied.
