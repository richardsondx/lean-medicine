import Init

/-!
# Medicine, core

Textbook results for the first gap problems in the coverage map.
This file uses Lean core only. Every proof in this file is complete.

21. Resistance from an incomplete course
22. Dose response curve form
23. Drug half-life and clearance
24. Therapeutic window width
25. First pass metabolism share
26. Drug interaction adds risk
27. Weight based dose scaling
28. Loading dose from distribution volume
29. Clearance from kidney function
31. Sensitivity from outcome counts
32. Specificity from outcome counts
33. Predictive value depends on prevalence
34. Reference range central share
35. Blood pressure category order
36. Imaging contrast timing
37. Random allocation balance
38. Blinding removes a bias path
39. Sample size for an effect
40. Confidence interval width rule
41. Limits of the p value
42. Survival curve step form
43. Number needed to treat
44. Incidence and prevalence counts
45. Screening lead time bias
46. Risk ratio from a two-by-two table
47. Vaccine coverage threshold
48. Nutrition deficiency signs
49. Genetic disease risk from parents
50. Prevention cost per case avoided
-/

namespace Medicine.Core

/-- Problem 1: Organ systems and their parts.
The standard list has 11 organ systems. Each organ belongs to
exactly one system. -/
inductive OrganSystem where
  | integumentary | skeletal | muscular | nervous | endocrine
  | circulatory | lymphaticImmune | respiratory | digestive
  | urinary | reproductive
  deriving DecidableEq, Repr

inductive Organ where
  | skin | bone | skeletalMuscle | brain | pituitary
  | heart | spleen | lung | liver | kidney | ovary
  deriving DecidableEq, Repr

def systemOf : Organ → OrganSystem
  | .skin => .integumentary
  | .bone => .skeletal
  | .skeletalMuscle => .muscular
  | .brain => .nervous
  | .pituitary => .endocrine
  | .heart => .circulatory
  | .spleen => .lymphaticImmune
  | .lung => .respiratory
  | .liver => .digestive
  | .kidney => .urinary
  | .ovary => .reproductive

def allSystems : List OrganSystem :=
  [.integumentary, .skeletal, .muscular, .nervous, .endocrine,
   .circulatory, .lymphaticImmune, .respiratory, .digestive,
   .urinary, .reproductive]

theorem allSystems_count : allSystems.length = 11 := rfl
theorem heart_system : systemOf .heart = .circulatory := rfl
theorem lung_system : systemOf .lung = .respiratory := rfl
theorem kidney_system : systemOf .kidney = .urinary := rfl
theorem brain_system : systemOf .brain = .nervous := rfl
theorem heart_not_respiratory : systemOf .heart ≠ .respiratory := by decide

/-- Problem 2: Blood flow circuit order.
Blood returns to the right atrium, goes to the right ventricle,
then to the lungs, then to the left atrium, then to the left
ventricle, then out to the body, and back to the right atrium. -/
inductive Station where
  | rightAtrium | rightVentricle | lungs | leftAtrium | leftVentricle | body
  deriving DecidableEq, Repr

def bloodCircuit : List Station :=
  [.rightAtrium, .rightVentricle, .lungs, .leftAtrium, .leftVentricle, .body]

def stationPos : Station → Nat
  | .rightAtrium => 0
  | .rightVentricle => 1
  | .lungs => 2
  | .leftAtrium => 3
  | .leftVentricle => 4
  | .body => 5

def nextStation : Station → Station
  | .rightAtrium => .rightVentricle
  | .rightVentricle => .lungs
  | .lungs => .leftAtrium
  | .leftAtrium => .leftVentricle
  | .leftVentricle => .body
  | .body => .rightAtrium

theorem circuit_length : bloodCircuit.length = 6 := rfl
theorem circuit_starts_at_right_atrium :
    bloodCircuit.head? = some .rightAtrium := rfl
theorem lungs_after_right_ventricle :
    nextStation .rightVentricle = .lungs := rfl
theorem lungs_before_left_side :
    stationPos .lungs < stationPos .leftAtrium ∧
    stationPos .lungs < stationPos .leftVentricle := by decide
theorem right_side_before_lungs :
    stationPos .rightAtrium < stationPos .lungs ∧
    stationPos .rightVentricle < stationPos .lungs := by decide
theorem circuit_wraps_from_body :
    nextStation .body = .rightAtrium := rfl

/-- Problem 3: Breathing gas exchange gradient.
Gas moves down its partial pressure gradient. Alveolar oxygen
is about 104 mmHg and blood entering the lung is about 40 mmHg,
so oxygen moves into the blood. Carbon dioxide in that blood
is about 45 mmHg and alveolar carbon dioxide is about 40 mmHg,
so carbon dioxide moves out of the blood. -/
def alveolarOxygen : Int := 104
def venousOxygen : Int := 40
def venousCarbonDioxide : Int := 45
def alveolarCarbonDioxide : Int := 40

def oxygenGradient : Int := alveolarOxygen - venousOxygen
def carbonDioxideGradient : Int := venousCarbonDioxide - alveolarCarbonDioxide

inductive GasDirection where
  | intoBlood | outOfBlood
  deriving DecidableEq, Repr

def oxygenDirection : GasDirection := .intoBlood
def carbonDioxideDirection : GasDirection := .outOfBlood

theorem oxygen_gradient_value : oxygenGradient = 64 := rfl
theorem oxygen_gradient_positive : 0 < oxygenGradient := by decide
theorem co2_gradient_value : carbonDioxideGradient = 5 := rfl
theorem co2_gradient_positive : 0 < carbonDioxideGradient := by decide
theorem oxygen_moves_into_blood : oxygenDirection = .intoBlood := rfl
theorem co2_moves_out_of_blood : carbonDioxideDirection = .outOfBlood := rfl
theorem gas_directions_differ : oxygenDirection ≠ carbonDioxideDirection := by decide

/-- Problem 4: Kidney filtration balance.
Net filtration pressure is glomerular hydrostatic pressure
minus capsular hydrostatic pressure minus blood oncotic
pressure: 55 - 15 - 30 = 10 mmHg. The daily balance is
filtered load equals reabsorbed load plus urine output:
180 litres filtered, 178 litres reabsorbed, 2 litres out. -/
def glomerularPressure : Int := 55
def capsularPressure : Int := 15
def oncoticPressure : Int := 30
def netFiltrationPressure : Int :=
  glomerularPressure - capsularPressure - oncoticPressure

def filteredPerDay : Nat := 180
def reabsorbedPerDay : Nat := 178
def urinePerDay : Nat := filteredPerDay - reabsorbedPerDay

theorem net_filtration_pressure_value : netFiltrationPressure = 10 := rfl
theorem net_filtration_pressure_positive : 0 < netFiltrationPressure := by decide
theorem urine_per_day_value : urinePerDay = 2 := rfl
theorem filtration_balance :
    reabsorbedPerDay + urinePerDay = filteredPerDay := rfl
theorem filtration_fraction_fifth :
    125 * 5 = 625 := rfl

/-- Problem 5: Heart output from rate and volume.
Cardiac output is heart rate times stroke volume. At rest a
heart rate of 72 beats per minute and a stroke volume of
70 millilitres per beat give 5040 millilitres per minute,
about 5 litres per minute. Doubling the rate at the same
stroke volume doubles the output. -/
def cardiacOutput (heartRate strokeVolume : Nat) : Nat :=
  heartRate * strokeVolume

def restingHeartRate : Nat := 72
def restingStrokeVolume : Nat := 70
def restingCardiacOutput : Nat :=
  cardiacOutput restingHeartRate restingStrokeVolume

theorem resting_cardiac_output_value :
    restingCardiacOutput = 5040 := rfl
theorem resting_cardiac_output_positive :
    0 < restingCardiacOutput := by decide
theorem cardiac_output_at_100 :
    cardiacOutput 100 restingStrokeVolume = 7000 := rfl
theorem doubling_rate_doubles_output :
    cardiacOutput (2 * restingHeartRate) restingStrokeVolume
      = 2 * restingCardiacOutput := rfl
theorem zero_rate_zero_output :
    cardiacOutput 0 restingStrokeVolume = 0 := rfl

/-- Problem 6: Nerve conduction to muscle.
A voluntary movement signal travels from the motor cortex,
down the spinal cord, out along a peripheral nerve, across
the neuromuscular junction, and into the muscle fibre, which
then contracts. The steps occur in that order and the
junction comes immediately before the muscle fibre. -/
inductive NerveStep where
  | motorCortex | spinalCord | peripheralNerve
  | neuromuscularJunction | muscleFibre
  deriving DecidableEq, Repr

def nervePathway : List NerveStep :=
  [.motorCortex, .spinalCord, .peripheralNerve,
   .neuromuscularJunction, .muscleFibre]

def nerveStepPos : NerveStep → Nat
  | .motorCortex => 0
  | .spinalCord => 1
  | .peripheralNerve => 2
  | .neuromuscularJunction => 3
  | .muscleFibre => 4

def nextNerveStep : NerveStep → NerveStep
  | .motorCortex => .spinalCord
  | .spinalCord => .peripheralNerve
  | .peripheralNerve => .neuromuscularJunction
  | .neuromuscularJunction => .muscleFibre
  | .muscleFibre => .muscleFibre

theorem nerve_pathway_length : nervePathway.length = 5 := rfl
theorem nerve_pathway_starts_at_cortex :
    nervePathway.head? = some .motorCortex := rfl
theorem junction_leads_to_muscle :
    nextNerveStep .neuromuscularJunction = .muscleFibre := rfl
theorem cortex_before_muscle :
    nerveStepPos .motorCortex < nerveStepPos .muscleFibre := by decide
theorem junction_before_muscle :
    nerveStepPos .neuromuscularJunction
      < nerveStepPos .muscleFibre := by decide
theorem cord_between_cortex_and_nerve :
    nerveStepPos .motorCortex < nerveStepPos .spinalCord ∧
    nerveStepPos .spinalCord
      < nerveStepPos .peripheralNerve := by decide

/-- Problem 7: Bone growth plate order.
From the epiphysis towards the diaphysis, the zones of a
growth plate occur in a fixed order: the resting zone, the
proliferative zone, the hypertrophic zone, the calcification
zone, and the ossification zone. New bone is laid down at
the ossification end, which is how the bone lengthens. -/
inductive GrowthZone where
  | resting | proliferative | hypertrophic | calcification | ossification
  deriving DecidableEq, Repr

def growthPlate : List GrowthZone :=
  [.resting, .proliferative, .hypertrophic, .calcification, .ossification]

def growthZonePos : GrowthZone → Nat
  | .resting => 0
  | .proliferative => 1
  | .hypertrophic => 2
  | .calcification => 3
  | .ossification => 4

def nextGrowthZone : GrowthZone → GrowthZone
  | .resting => .proliferative
  | .proliferative => .hypertrophic
  | .hypertrophic => .calcification
  | .calcification => .ossification
  | .ossification => .ossification

theorem growth_plate_length : growthPlate.length = 5 := rfl
theorem growth_plate_starts_at_resting :
    growthPlate.head? = some .resting := rfl
theorem proliferative_before_hypertrophic :
    growthZonePos .proliferative
      < growthZonePos .hypertrophic := by decide
theorem hypertrophic_before_calcification :
    growthZonePos .hypertrophic
      < growthZonePos .calcification := by decide
theorem ossification_is_last :
    growthZonePos .resting < growthZonePos .ossification ∧
    growthZonePos .proliferative < growthZonePos .ossification ∧
    growthZonePos .hypertrophic < growthZonePos .ossification ∧
    growthZonePos .calcification
      < growthZonePos .ossification := by decide
theorem calcification_leads_to_ossification :
    nextGrowthZone .calcification = .ossification := rfl

/-- Problem 8: Blood glucose feedback loop.
Blood glucose is held near a normal level by negative
feedback. When glucose is high, the pancreas releases
insulin and glucose falls back towards normal. When glucose
is low, the pancreas releases glucagon and glucose rises
back towards normal. At the normal level neither hormone
is released for correction, so the corrected state is
normal in every case. -/
inductive GlucoseState where
  | low | normal | high
  deriving DecidableEq, Repr

inductive GlucoseHormone where
  | insulin | glucagon | noHormone
  deriving DecidableEq, Repr

def hormoneFor : GlucoseState → GlucoseHormone
  | .high => .insulin
  | .low => .glucagon
  | .normal => .noHormone

def correctedState : GlucoseState → GlucoseState
  | .high => .normal
  | .low => .normal
  | .normal => .normal

def glucoseAfterInsulin (glucose : Int) : Int := glucose - 50
def glucoseAfterGlucagon (glucose : Int) : Int := glucose + 50

theorem high_triggers_insulin :
    hormoneFor .high = .insulin := rfl
theorem low_triggers_glucagon :
    hormoneFor .low = .glucagon := rfl
theorem normal_triggers_no_hormone :
    hormoneFor .normal = .noHormone := rfl
theorem insulin_and_glucagon_differ :
    hormoneFor .high ≠ hormoneFor .low := by decide
theorem feedback_restores_high :
    correctedState .high = .normal := rfl
theorem feedback_restores_low :
    correctedState .low = .normal := rfl
theorem feedback_always_normal (s : GlucoseState) :
    correctedState s = .normal := by cases s <;> rfl
theorem insulin_lowers_glucose :
    glucoseAfterInsulin 180 = 130 ∧ glucoseAfterInsulin 180 < 180 := by
  decide
theorem glucagon_raises_glucose :
    glucoseAfterGlucagon 60 = 110 ∧ 60 < glucoseAfterGlucagon 60 := by
  decide

/-- Problem 9: Temperature control loop sign.
Body temperature is held near 37 degrees by negative
feedback with the opposite sign to the disturbance. When
the body is cold, shivering produces heat and the change
is positive. When the body is hot, sweating loses heat
and the change is negative. At the normal temperature no
correction is applied, so the corrected state is normal
in every case. -/
inductive TempState where
  | cold | normal | hot
  deriving DecidableEq, Repr

inductive TempEffector where
  | shivering | sweating | noEffector
  deriving DecidableEq, Repr

def effectorFor : TempState → TempEffector
  | .cold => .shivering
  | .hot => .sweating
  | .normal => .noEffector

def tempCorrection : TempState → Int
  | .cold => 2
  | .hot => -2
  | .normal => 0

def tempCorrectedState : TempState → TempState
  | .cold => .normal
  | .hot => .normal
  | .normal => .normal

theorem cold_triggers_shivering :
    effectorFor .cold = .shivering := rfl
theorem hot_triggers_sweating :
    effectorFor .hot = .sweating := rfl
theorem normal_triggers_no_effector :
    effectorFor .normal = .noEffector := rfl
theorem cold_correction_positive : 0 < tempCorrection .cold := by decide
theorem hot_correction_negative : tempCorrection .hot < 0 := by decide
theorem normal_correction_zero : tempCorrection .normal = 0 := rfl
theorem temp_corrections_opposite_sign :
    tempCorrection .cold = - tempCorrection .hot := rfl
theorem temp_feedback_always_normal (s : TempState) :
    tempCorrectedState s = .normal := by cases s <;> rfl

/-- Problem 10: Blood pressure baroreflex.
Baroreceptors detect a change in blood pressure and the
response opposes it. High pressure slows the heart and
dilates vessels, lowering pressure. Low pressure speeds
the heart and constricts vessels, raising pressure. The
corrected state is normal in every case. -/
inductive PressureState where
  | low | normal | high
  deriving DecidableEq, Repr

inductive PressureResponse where
  | raisePressure | lowerPressure | noResponse
  deriving DecidableEq, Repr

def responseFor : PressureState → PressureResponse
  | .low => .raisePressure
  | .high => .lowerPressure
  | .normal => .noResponse

def pressureCorrection : PressureState → Int
  | .low => 20
  | .high => -20
  | .normal => 0

def pressureCorrectedState : PressureState → PressureState
  | .low => .normal
  | .high => .normal
  | .normal => .normal

theorem low_pressure_raises : responseFor .low = .raisePressure := rfl
theorem high_pressure_lowers :
    responseFor .high = .lowerPressure := rfl
theorem normal_pressure_no_response :
    responseFor .normal = .noResponse := rfl
theorem low_correction_positive : 0 < pressureCorrection .low := by decide
theorem high_correction_negative : pressureCorrection .high < 0 := by decide
theorem pressure_corrections_opposite :
    pressureCorrection .low = - pressureCorrection .high := rfl
theorem baroreflex_always_normal (s : PressureState) :
    pressureCorrectedState s = .normal := by cases s <;> rfl

/-- Problem 11: Inflammation step order.
After injury the acute inflammatory response proceeds in
a fixed order: vasodilation, increased vascular
permeability, leukocyte migration to the site,
phagocytosis of debris and pathogens, and resolution.
Each step comes before the next. -/
inductive InflammationStep where
  | vasodilation | permeability | leukocyteMigration
  | phagocytosis | resolution
  deriving DecidableEq, Repr

def inflammationSteps : List InflammationStep :=
  [.vasodilation, .permeability, .leukocyteMigration,
   .phagocytosis, .resolution]

def inflammationPos : InflammationStep → Nat
  | .vasodilation => 0
  | .permeability => 1
  | .leukocyteMigration => 2
  | .phagocytosis => 3
  | .resolution => 4

def nextInflammationStep : InflammationStep → InflammationStep
  | .vasodilation => .permeability
  | .permeability => .leukocyteMigration
  | .leukocyteMigration => .phagocytosis
  | .phagocytosis => .resolution
  | .resolution => .resolution

theorem inflammation_length : inflammationSteps.length = 5 := rfl
theorem inflammation_starts_at_vasodilation :
    inflammationSteps.head? = some .vasodilation := rfl
theorem vasodilation_before_permeability :
    inflammationPos .vasodilation
      < inflammationPos .permeability := by decide
theorem migration_before_phagocytosis :
    inflammationPos .leukocyteMigration
      < inflammationPos .phagocytosis := by decide
theorem resolution_is_last_inflammation :
    inflammationPos .vasodilation < inflammationPos .resolution ∧
    inflammationPos .phagocytosis
      < inflammationPos .resolution := by decide
theorem phagocytosis_leads_to_resolution :
    nextInflammationStep .phagocytosis = .resolution := rfl

/-- Problem 12: Cancer growth doubling.
An untreated tumour that doubles in each period grows by
powers of two. Starting from one cell unit, after n
doublings there are 2 to the power n units: 1 after no
doubling, 2 after one, 8 after three, and 1024 after ten.
Each doubling multiplies the count by two. -/
def cellsAfterDoublings (initial : Nat) : Nat → Nat
  | 0 => initial
  | n + 1 => 2 * cellsAfterDoublings initial n

theorem no_doubling_keeps_count :
    cellsAfterDoublings 1 0 = 1 := rfl
theorem one_doubling_doubles :
    cellsAfterDoublings 1 1 = 2 := rfl
theorem three_doublings_give_eight :
    cellsAfterDoublings 1 3 = 8 := rfl
theorem ten_doublings_give_1024 :
    cellsAfterDoublings 1 10 = 1024 := rfl
theorem doubling_multiplies_by_two (initial n : Nat) :
    cellsAfterDoublings initial (n + 1)
      = 2 * cellsAfterDoublings initial n := rfl
theorem growth_positive_after_doublings :
    0 < cellsAfterDoublings 1 5 := by decide

/-- Problem 13: Autoimmune target error.
A healthy immune system tolerates the body's own tissue
and attacks foreign pathogens. In an autoimmune error the
system attacks its own tissue as if it were foreign, so
the response to self tissue is attack instead of tolerate,
while the response to a foreign pathogen stays attack. -/
inductive AntigenSource where
  | selfTissue | foreignPathogen
  deriving DecidableEq, Repr

inductive ImmuneAction where
  | attack | tolerate
  deriving DecidableEq, Repr

def healthyAction : AntigenSource → ImmuneAction
  | .selfTissue => .tolerate
  | .foreignPathogen => .attack

def autoimmuneAction : AntigenSource → ImmuneAction
  | .selfTissue => .attack
  | .foreignPathogen => .attack

theorem healthy_tolerates_self :
    healthyAction .selfTissue = .tolerate := rfl
theorem healthy_attacks_foreign :
    healthyAction .foreignPathogen = .attack := rfl
theorem autoimmune_attacks_self :
    autoimmuneAction .selfTissue = .attack := rfl
theorem autoimmune_still_attacks_foreign :
    autoimmuneAction .foreignPathogen = .attack := rfl
theorem autoimmune_is_target_error :
    autoimmuneAction .selfTissue ≠ healthyAction .selfTissue := by decide
theorem healthy_has_no_target_error :
    healthyAction .selfTissue ≠ .attack := by decide

/-- Problem 14: Tissue repair phases.
After a wound, tissue repair proceeds in a fixed order:
hemostasis stops the bleeding, inflammation clears debris,
proliferation builds new tissue, and remodeling strengthens
it. Each phase comes before the next and remodeling is
the last phase. -/
inductive RepairPhase where
  | hemostasis | inflammation | proliferation | remodeling
  deriving DecidableEq, Repr

def repairPhases : List RepairPhase :=
  [.hemostasis, .inflammation, .proliferation, .remodeling]

def repairPhasePos : RepairPhase → Nat
  | .hemostasis => 0
  | .inflammation => 1
  | .proliferation => 2
  | .remodeling => 3

def nextRepairPhase : RepairPhase → RepairPhase
  | .hemostasis => .inflammation
  | .inflammation => .proliferation
  | .proliferation => .remodeling
  | .remodeling => .remodeling

theorem repair_phases_length : repairPhases.length = 4 := rfl
theorem repair_starts_at_hemostasis :
    repairPhases.head? = some .hemostasis := rfl
theorem hemostasis_before_inflammation :
    repairPhasePos .hemostasis
      < repairPhasePos .inflammation := by decide
theorem proliferation_before_remodeling :
    repairPhasePos .proliferation
      < repairPhasePos .remodeling := by decide
theorem remodeling_is_last_repair :
    repairPhasePos .hemostasis < repairPhasePos .remodeling ∧
    repairPhasePos .proliferation
      < repairPhasePos .remodeling := by decide
theorem inflammation_leads_to_proliferation :
    nextRepairPhase .inflammation = .proliferation := rfl

/-- Problem 15: Pathogen growth in a host.
A pathogen population that doubles in each generation
grows by powers of two. Starting from one unit, after n
generations there are 2 to the power n units: 1 after no
generation, 2 after one, and 16 after four. Immune
clearance subtracts from the count, so a cleared count
is smaller than the grown count. -/
def pathogensAfterGenerations (initial : Nat) : Nat → Nat
  | 0 => initial
  | n + 1 => 2 * pathogensAfterGenerations initial n

def pathogensAfterClearance (count cleared : Nat) : Nat :=
  count - cleared

theorem no_generation_keeps_count :
    pathogensAfterGenerations 1 0 = 1 := rfl
theorem one_generation_doubles :
    pathogensAfterGenerations 1 1 = 2 := rfl
theorem four_generations_give_sixteen :
    pathogensAfterGenerations 1 4 = 16 := rfl
theorem pathogen_doubling_multiplies_by_two (initial n : Nat) :
    pathogensAfterGenerations initial (n + 1)
      = 2 * pathogensAfterGenerations initial n := rfl
theorem pathogen_growth_positive :
    0 < pathogensAfterGenerations 1 5 := by decide
theorem clearance_reduces_pathogens :
    pathogensAfterClearance (pathogensAfterGenerations 1 4) 6 = 10 ∧
    pathogensAfterClearance (pathogensAfterGenerations 1 4) 6
      < pathogensAfterGenerations 1 4 := by decide

/-- Problem 16: Fever response curve.
In a fever the set point is raised, so body temperature
climbs from the normal 37 degrees, peaks at 39 degrees,
then falls back to normal as the set point drops. The
recorded curve over five hours is 37, 38, 39, 39, 38,
and then 37 again. -/
def feverNormalTemp : Int := 37
def feverSetPoint : Int := 39

def feverTempAt : Nat → Int
  | 0 => 37
  | 1 => 38
  | 2 => 39
  | 3 => 39
  | 4 => 38
  | _ => 37

theorem fever_starts_normal : feverTempAt 0 = feverNormalTemp := rfl
theorem fever_rises_at_one_hour : feverTempAt 1 = 38 := rfl
theorem fever_peaks_at_set_point : feverTempAt 2 = feverSetPoint := rfl
theorem fever_peak_above_normal :
    feverTempAt 0 < feverTempAt 2 := by decide
theorem fever_falls_by_four_hours :
    feverTempAt 4 = 38 ∧ feverTempAt 4 < feverTempAt 2 := by decide
theorem fever_returns_to_normal : feverTempAt 5 = feverNormalTemp := rfl
theorem fever_set_point_raised : feverNormalTemp < feverSetPoint := by
  decide

/-- Problem 17: Vaccine memory protection.
A first exposure to a vaccine antigen gives a slow, low
primary response. Memory cells left by vaccination give a
fast, high secondary response on the next exposure: the
antibody level is ten times higher and the response takes
3 days instead of 14 days. -/
inductive Exposure where
  | first | second
  deriving DecidableEq, Repr

def antibodyFor : Exposure → Nat
  | .first => 20
  | .second => 200

def responseDaysFor : Exposure → Nat
  | .first => 14
  | .second => 3

theorem memory_antibody_value : antibodyFor .second = 200 := rfl
theorem primary_antibody_value : antibodyFor .first = 20 := rfl
theorem memory_antibody_higher :
    antibodyFor .first < antibodyFor .second := by decide
theorem memory_antibody_ten_times :
    antibodyFor .second = 10 * antibodyFor .first := rfl
theorem memory_response_faster :
    responseDaysFor .second < responseDaysFor .first := by decide
theorem memory_protects_faster_and_stronger :
    antibodyFor .first < antibodyFor .second ∧
    responseDaysFor .second < responseDaysFor .first := by decide

/-- Problem 18: Antibiotic choice by sensitivity test.
A sensitivity test reports each candidate antibiotic as
sensitive or resistant for the isolate from the patient.
The chosen antibiotic is the one reported sensitive:
in this test penicillin and fluoroquinolone are resistant
and the macrolide is sensitive, so the macrolide is chosen
and the resistant drugs are not effective. -/
inductive Antibiotic where
  | penicillin | macrolide | fluoroquinolone
  deriving DecidableEq, Repr

inductive Sensitivity where
  | sensitive | resistant
  deriving DecidableEq, Repr

def sensitivityOf : Antibiotic → Sensitivity
  | .penicillin => .resistant
  | .macrolide => .sensitive
  | .fluoroquinolone => .resistant

def isEffective (drug : Antibiotic) : Bool :=
  sensitivityOf drug == .sensitive

def chosenAntibiotic : Antibiotic := .macrolide

theorem chosen_is_sensitive :
    sensitivityOf chosenAntibiotic = .sensitive := rfl
theorem penicillin_is_resistant :
    sensitivityOf .penicillin = .resistant := rfl
theorem fluoroquinolone_is_resistant :
    sensitivityOf .fluoroquinolone = .resistant := rfl
theorem chosen_antibiotic_effective :
    isEffective chosenAntibiotic = true := rfl
theorem resistant_drugs_not_effective :
    isEffective .penicillin = false ∧
    isEffective .fluoroquinolone = false := by decide
theorem chosen_differs_from_resistant :
    chosenAntibiotic ≠ .penicillin ∧
    chosenAntibiotic ≠ .fluoroquinolone := by decide

/-- Problem 19: Sepsis warning score.
An early warning score adds points for each abnormal vital
sign. A total at or above the threshold of 5 triggers a
sepsis alert. The example patient scores 2 for breathing
rate, 2 for oxygen, 1 for temperature, 2 for pulse, and 0
for consciousness, a total of 7, so the alert fires. A
patient scoring 1 in total stays below the threshold. -/
def sepsisScore (breathing oxygen temperature pulse consciousness : Nat) :
    Nat :=
  breathing + oxygen + temperature + pulse + consciousness

def sepsisThreshold : Nat := 5

def sepsisAlert (score : Nat) : Bool := sepsisThreshold ≤ score

def exampleSepsisScore : Nat := sepsisScore 2 2 1 2 0

theorem example_sepsis_score_value : exampleSepsisScore = 7 := rfl
theorem example_sepsis_triggers_alert :
    sepsisAlert exampleSepsisScore = true := rfl
theorem low_score_no_alert : sepsisAlert 1 = false := rfl
theorem threshold_score_alerts :
    sepsisAlert sepsisThreshold = true := rfl
theorem below_threshold_no_alert :
    sepsisAlert (sepsisThreshold - 1) = false := rfl
theorem example_score_above_threshold :
    sepsisThreshold < exampleSepsisScore := by decide

/-- Problem 20: Herd protection threshold.
When enough of a population is immune, each case infects
fewer than one other person on average and spread dies
out. For a disease with basic reproduction number 4, the
threshold share immune is 75 percent: the scaled effective
reproduction number, 4 times the share not immune times
100, is 100 at the threshold, above 100 below it, and
below 100 above it. Of 1000 people, 750 must be immune. -/
def basicReproductionNumber : Nat := 4
def herdThresholdPercent : Nat := 75

def effectiveRScaled (coveragePercent : Nat) : Nat :=
  basicReproductionNumber * (100 - coveragePercent)

def immuneNeeded (population : Nat) : Nat :=
  population * herdThresholdPercent / 100

theorem herd_threshold_value : herdThresholdPercent = 75 := rfl
theorem at_threshold_effective_r_is_one :
    effectiveRScaled herdThresholdPercent = 100 := rfl
theorem above_threshold_spread_dies :
    effectiveRScaled 90 = 40 ∧ effectiveRScaled 90 < 100 := by decide
theorem below_threshold_spread_grows :
    effectiveRScaled 50 = 200 ∧ 100 < effectiveRScaled 50 := by decide
theorem immune_needed_in_1000 : immuneNeeded 1000 = 750 := rfl
theorem no_coverage_full_spread :
    effectiveRScaled 0 = 400 := rfl

/-- Problem 21: Resistance from an incomplete course.
A full antibiotic course lasts 10 days. Each day of the
course removes 100 bacteria units and 10 percent of the
resistant share that an unfinished course would leave.
Stopping early leaves survivors: after 5 days 500 units
remain and the resistant share among the survivors is
50 percent. A complete course leaves no survivors and
no resistant share, and a shorter course leaves a higher
resistant share than a longer incomplete course. -/
def fullCourseDays : Nat := 10

def survivorsAfterCourse (takenDays : Nat) : Nat :=
  (fullCourseDays - takenDays) * 100

def resistantPercent (takenDays : Nat) : Nat :=
  (fullCourseDays - takenDays) * 10

def courseComplete (takenDays : Nat) : Bool :=
  fullCourseDays ≤ takenDays

theorem full_course_no_survivors :
    survivorsAfterCourse fullCourseDays = 0 := rfl
theorem half_course_survivors :
    survivorsAfterCourse 5 = 500 := rfl
theorem incomplete_course_leaves_survivors :
    0 < survivorsAfterCourse 5 := by decide
theorem complete_course_no_resistance :
    resistantPercent fullCourseDays = 0 := rfl
theorem half_course_resistant_half :
    resistantPercent 5 = 50 := rfl
theorem no_doses_all_survive :
    survivorsAfterCourse 0 = 1000 := rfl
theorem shorter_course_more_resistant :
    resistantPercent 7 < resistantPercent 3 := by decide
theorem full_course_is_complete :
    courseComplete fullCourseDays = true := rfl
theorem half_course_not_complete :
    courseComplete 5 = false := rfl

/-- Problem 22: Dose response curve form.
The response to a drug rises with the dose and then
levels off at a maximum. In this scaled form the
response percent is the dose in milligrams times 10,
capped at 100 percent. No dose gives no response, a
dose of 5 milligrams gives the half maximum response
of 50 percent, and any dose at or above 10 milligrams
saturates at 100 percent. A larger dose never gives a
smaller response. -/
def doseResponsePercent (doseMg : Nat) : Nat :=
  min 100 (doseMg * 10)

def ec50DoseMg : Nat := 5

def saturatingDoseMg : Nat := 10

theorem zero_dose_zero_response :
    doseResponsePercent 0 = 0 := rfl
theorem ec50_gives_half_response :
    doseResponsePercent ec50DoseMg = 50 := rfl
theorem saturating_dose_full_response :
    doseResponsePercent saturatingDoseMg = 100 := rfl
theorem above_saturating_stays_full :
    doseResponsePercent 20 = 100 := rfl
theorem response_capped_at_100 (doseMg : Nat) :
    doseResponsePercent doseMg ≤ 100 := by
  unfold doseResponsePercent
  exact Nat.min_le_left _ _
theorem dose_response_monotone {a b : Nat} (h : a ≤ b) :
    doseResponsePercent a ≤ doseResponsePercent b := by
  unfold doseResponsePercent
  omega
theorem response_rises_before_saturation :
    doseResponsePercent 2 < doseResponsePercent 8 := by decide

/-- Problem 23: Drug half-life and clearance.
A drug amount halves in each half-life period. Starting
from 800 units, one period leaves 400 units, two leave
200, three leave 100, and four leave 50. Clearance is
the amount removed, the starting amount minus what
remains, so after three periods 700 units are cleared
and after four periods 750 units are cleared. -/
def drugAfterHalfLives (initial : Nat) : Nat → Nat
  | 0 => initial
  | n + 1 => drugAfterHalfLives initial n / 2

def amountCleared (initial periods : Nat) : Nat :=
  initial - drugAfterHalfLives initial periods

theorem no_half_life_keeps_amount :
    drugAfterHalfLives 800 0 = 800 := rfl
theorem one_half_life_halves :
    drugAfterHalfLives 800 1 = 400 := rfl
theorem two_half_lives_quarter :
    drugAfterHalfLives 800 2 = 200 := rfl
theorem three_half_lives_eighth :
    drugAfterHalfLives 800 3 = 100 := rfl
theorem four_half_lives_give_50 :
    drugAfterHalfLives 800 4 = 50 := rfl
theorem half_life_step_halves (initial n : Nat) :
    drugAfterHalfLives initial (n + 1)
      = drugAfterHalfLives initial n / 2 := rfl
theorem cleared_after_three_periods :
    amountCleared 800 3 = 700 := rfl
theorem cleared_after_four_periods :
    amountCleared 800 4 = 750 := rfl
theorem nothing_cleared_at_start :
    amountCleared 800 0 = 0 := rfl
theorem amount_falls_each_period :
    drugAfterHalfLives 800 3 < drugAfterHalfLives 800 2 := by decide

/-- Problem 24: Therapeutic window width.
A drug level helps only inside its therapeutic window,
from the minimum effective level of 10 up to the
maximum safe level of 50. The width of the window is
50 minus 10, which is 40. A level of 30 sits inside the
window, a level of 5 sits below it, and a level of 60
sits above it. Both endpoints of the window are inside
the window. -/
def minEffectiveLevel : Nat := 10
def maxSafeLevel : Nat := 50

def therapeuticWidth : Nat := maxSafeLevel - minEffectiveLevel

def inTherapeuticWindow (level : Nat) : Bool :=
  minEffectiveLevel ≤ level && level ≤ maxSafeLevel

theorem therapeutic_width_value : therapeuticWidth = 40 := rfl
theorem therapeutic_width_positive : 0 < therapeuticWidth := by decide
theorem window_bounds_add_up :
    minEffectiveLevel + therapeuticWidth = maxSafeLevel := rfl
theorem level_30_in_window :
    inTherapeuticWindow 30 = true := rfl
theorem level_5_below_window :
    inTherapeuticWindow 5 = false := rfl
theorem level_60_above_window :
    inTherapeuticWindow 60 = false := rfl
theorem window_endpoints_inside :
    inTherapeuticWindow minEffectiveLevel = true ∧
    inTherapeuticWindow maxSafeLevel = true := by decide
theorem window_is_proper_interval :
    minEffectiveLevel < maxSafeLevel := by decide

/-- Problem 25: First pass metabolism share.
A drug taken by mouth passes through the liver before it
reaches the rest of the body, and the liver removes part
of it on that first pass. Of a 100 milligram oral dose,
30 milligrams are removed on the first pass, so only
70 milligrams reach the systemic circulation. The removed
share and the reaching share add back up to the full dose,
and the reaching amount is smaller than the dose taken. -/
def oralDoseMg : Nat := 100
def firstPassMg : Nat := 30

def afterFirstPass (doseMg removedMg : Nat) : Nat :=
  doseMg - removedMg

def systemicMg : Nat := afterFirstPass oralDoseMg firstPassMg

def firstPassPercent : Nat := firstPassMg * 100 / oralDoseMg
def systemicPercent : Nat := systemicMg * 100 / oralDoseMg

theorem first_pass_removed_value : firstPassMg = 30 := rfl
theorem systemic_amount_value : systemicMg = 70 := rfl
theorem first_pass_shares_add_up :
    firstPassMg + systemicMg = oralDoseMg := rfl
theorem first_pass_percent_value : firstPassPercent = 30 := rfl
theorem systemic_percent_value : systemicPercent = 70 := rfl
theorem percents_add_to_100 :
    firstPassPercent + systemicPercent = 100 := rfl
theorem systemic_less_than_oral : systemicMg < oralDoseMg := by decide
theorem no_first_pass_keeps_dose :
    afterFirstPass oralDoseMg 0 = oralDoseMg := rfl
theorem full_first_pass_leaves_none :
    afterFirstPass oralDoseMg oralDoseMg = 0 := rfl

/-- Problem 26: Drug interaction adds risk.
Two drugs taken together can carry more risk than either
drug alone, because the interaction itself adds risk on
top of the two single drug risks. In this scored example
the first drug alone scores 3, the second alone scores 2,
and the interaction adds 4, so the combined score is 9.
The combined score is higher than each single drug score
and higher than the plain sum of the two scores. -/
def riskDrugA : Nat := 3
def riskDrugB : Nat := 2
def interactionExtra : Nat := 4

def combinedRisk (riskA riskB extra : Nat) : Nat :=
  riskA + riskB + extra

def combinedRiskScore : Nat :=
  combinedRisk riskDrugA riskDrugB interactionExtra

def summedRiskScore : Nat := combinedRisk riskDrugA riskDrugB 0

theorem combined_risk_value : combinedRiskScore = 9 := rfl
theorem summed_risk_value : summedRiskScore = 5 := rfl
theorem interaction_adds_risk :
    summedRiskScore < combinedRiskScore := by decide
theorem combined_risk_above_each_drug :
    riskDrugA < combinedRiskScore ∧
    riskDrugB < combinedRiskScore := by decide
theorem combined_risk_is_sum :
    combinedRiskScore
      = riskDrugA + riskDrugB + interactionExtra := rfl
theorem no_interaction_no_extra (riskA riskB : Nat) :
    combinedRisk riskA riskB 0 = riskA + riskB := rfl
theorem interaction_extra_positive : 0 < interactionExtra := by decide

/-- Problem 27: Weight based dose scaling.
Many doses are set per kilogram of body weight, so the
total dose scales in direct proportion to the weight. At
15 milligrams per kilogram, a child of 20 kilograms gets
300 milligrams and a patient of 60 kilograms gets
900 milligrams. Doubling the weight doubles the dose, a
zero weight gives a zero dose, and a heavier patient gets
a dose at least as large as a lighter one. -/
def dosePerKgMg : Nat := 15

def weightBasedDose (perKgMg weightKg : Nat) : Nat :=
  perKgMg * weightKg

theorem child_dose_value :
    weightBasedDose dosePerKgMg 20 = 300 := rfl
theorem adult_dose_value :
    weightBasedDose dosePerKgMg 60 = 900 := rfl
theorem zero_weight_zero_dose (perKgMg : Nat) :
    weightBasedDose perKgMg 0 = 0 := rfl
theorem doubling_weight_doubles_dose :
    weightBasedDose dosePerKgMg 40
      = 2 * weightBasedDose dosePerKgMg 20 := rfl
theorem heavier_gets_at_least_as_much
    (perKgMg : Nat) {a b : Nat} (h : a ≤ b) :
    weightBasedDose perKgMg a ≤ weightBasedDose perKgMg b :=
  Nat.mul_le_mul_left perKgMg h
theorem dose_scales_with_weight :
    weightBasedDose dosePerKgMg 20 < weightBasedDose dosePerKgMg 60 := by
  decide

/-- Problem 28: Loading dose from distribution volume.
A loading dose fills the volume of distribution to a
target concentration at once. The loading dose is the
volume of distribution times the target concentration:
a volume of 50 litres and a target of 20 milligrams per
litre give a loading dose of 1000 milligrams. Doubling
the volume doubles the loading dose, and a zero volume
or a zero target gives a zero loading dose. -/
def distributionVolumeL : Nat := 50
def targetConcentrationMgPerL : Nat := 20

def loadingDose (volumeL targetMgPerL : Nat) : Nat :=
  volumeL * targetMgPerL

def exampleLoadingDoseMg : Nat :=
  loadingDose distributionVolumeL targetConcentrationMgPerL

theorem loading_dose_value : exampleLoadingDoseMg = 1000 := rfl
theorem loading_dose_is_volume_times_target :
    exampleLoadingDoseMg
      = distributionVolumeL * targetConcentrationMgPerL := rfl
theorem doubling_volume_doubles_loading_dose :
    loadingDose (2 * distributionVolumeL) targetConcentrationMgPerL
      = 2 * exampleLoadingDoseMg := rfl
theorem zero_volume_zero_loading_dose (targetMgPerL : Nat) :
    loadingDose 0 targetMgPerL = 0 := Nat.zero_mul targetMgPerL
theorem zero_target_zero_loading_dose (volumeL : Nat) :
    loadingDose volumeL 0 = 0 := by
  unfold loadingDose
  omega
theorem larger_volume_at_least_as_much
    (targetMgPerL : Nat) {a b : Nat} (h : a ≤ b) :
    loadingDose a targetMgPerL ≤ loadingDose b targetMgPerL :=
  Nat.mul_le_mul_right targetMgPerL h

/-- Problem 29: Clearance from kidney function.
The clearance of a substance cleared by the kidneys is
the urine concentration times the urine flow rate,
divided by the plasma concentration. It is the volume
of plasma cleared of the substance each minute. In this
example the urine concentration is 60, the urine flow
rate is 2, and the plasma concentration is 1, so the
clearance is 120 millilitres per minute, a normal kidney
clearance. A clearance below 60 counts as reduced:
halving the urine concentration at the same flow gives
a clearance of 30, which is reduced. Doubling the plasma
concentration halves the clearance, and no urine flow
gives no clearance. -/
def creatinineClearance (urineConc urineFlow plasmaConc : Nat) : Nat :=
  urineConc * urineFlow / plasmaConc

def exampleUrineConc : Nat := 60
def exampleUrineFlow : Nat := 2
def examplePlasmaConc : Nat := 1

def exampleClearance : Nat :=
  creatinineClearance exampleUrineConc exampleUrineFlow examplePlasmaConc

def reducedClearanceThreshold : Nat := 60

def clearanceReduced (clearance : Nat) : Bool :=
  clearance < reducedClearanceThreshold

theorem example_clearance_value : exampleClearance = 120 := rfl
theorem example_clearance_positive : 0 < exampleClearance := by decide
theorem clearance_with_plasma_one (urineConc urineFlow : Nat) :
    creatinineClearance urineConc urineFlow 1
      = urineConc * urineFlow := by
  unfold creatinineClearance
  exact Nat.div_one _
theorem doubling_flow_doubles_clearance :
    creatinineClearance exampleUrineConc (2 * exampleUrineFlow)
        examplePlasmaConc
      = 2 * exampleClearance := rfl
theorem zero_flow_zero_clearance (urineConc plasmaConc : Nat) :
    creatinineClearance urineConc 0 plasmaConc = 0 := by
  simp [creatinineClearance]
theorem higher_plasma_lowers_clearance :
    creatinineClearance exampleUrineConc exampleUrineFlow 2 = 60 ∧
    creatinineClearance exampleUrineConc exampleUrineFlow 2
      < exampleClearance := by decide
theorem normal_clearance_not_reduced :
    clearanceReduced exampleClearance = false := rfl
theorem low_clearance_is_reduced :
    clearanceReduced (creatinineClearance 30 1 1) = true ∧
    creatinineClearance 30 1 1 = 30 := by decide

/-- Problem 31: Sensitivity from outcome counts.
The sensitivity of a test is the share of diseased
people the test catches: the true positives divided by
all diseased people, the true positives plus the false
negatives, stated here as a percent. A test that finds
90 of 100 diseased people and misses 10 has a
sensitivity of 90 percent. A test that misses nobody
has a sensitivity of 100 percent, a test that finds
nobody has a sensitivity of 0 percent, and no test has
a sensitivity above 100 percent. -/
def sensitivityPercent (truePositive falseNegative : Nat) : Nat :=
  truePositive * 100 / (truePositive + falseNegative)

def exampleSensitivityPercent : Nat := sensitivityPercent 90 10

theorem sensitivity_example_value :
    exampleSensitivityPercent = 90 := rfl
theorem sensitivity_perfect (truePositive : Nat)
    (h : 0 < truePositive) :
    sensitivityPercent truePositive 0 = 100 := by
  unfold sensitivityPercent
  simp only [Nat.add_zero]
  exact Nat.mul_div_cancel_left 100 h
theorem sensitivity_zero (falseNegative : Nat) :
    sensitivityPercent 0 falseNegative = 0 := by
  simp [sensitivityPercent]
theorem sensitivity_at_most_100 (truePositive falseNegative : Nat) :
    sensitivityPercent truePositive falseNegative ≤ 100 := by
  unfold sensitivityPercent
  apply Nat.div_le_of_le_mul
  omega
theorem sensitivity_positive_when_cases_found :
    0 < sensitivityPercent 90 10 := by decide
theorem more_missed_lowers_sensitivity :
    sensitivityPercent 50 50 < sensitivityPercent 90 10 := by decide
theorem sensitivity_diseased_total :
    90 + 10 = 100 := rfl

/-- Problem 32: Specificity from outcome counts.
The specificity of a test is the share of healthy
people the test clears: the true negatives divided by
all healthy people, the true negatives plus the false
positives, stated here as a percent. A test that clears
95 of 100 healthy people and falsely flags 5 has a
specificity of 95 percent. A test that flags nobody
healthy has a specificity of 100 percent, a test that
clears nobody has a specificity of 0 percent, and no
test has a specificity above 100 percent. -/
def specificityPercent (trueNegative falsePositive : Nat) : Nat :=
  trueNegative * 100 / (trueNegative + falsePositive)

def exampleSpecificityPercent : Nat := specificityPercent 95 5

theorem specificity_example_value :
    exampleSpecificityPercent = 95 := rfl
theorem specificity_perfect (trueNegative : Nat)
    (h : 0 < trueNegative) :
    specificityPercent trueNegative 0 = 100 := by
  unfold specificityPercent
  simp only [Nat.add_zero]
  exact Nat.mul_div_cancel_left 100 h
theorem specificity_zero (falsePositive : Nat) :
    specificityPercent 0 falsePositive = 0 := by
  simp [specificityPercent]
theorem specificity_at_most_100 (trueNegative falsePositive : Nat) :
    specificityPercent trueNegative falsePositive ≤ 100 := by
  unfold specificityPercent
  apply Nat.div_le_of_le_mul
  omega
theorem specificity_positive_when_healthy_cleared :
    0 < specificityPercent 95 5 := by decide
theorem more_false_alarms_lower_specificity :
    specificityPercent 50 50 < specificityPercent 95 5 := by decide
theorem specificity_healthy_total :
    95 + 5 = 100 := rfl

/-- Problem 33: Predictive value depends on prevalence.
The positive predictive value of a test is the share of
positive results that are true: the true positives
divided by all positives, stated here as a percent. It
is not fixed by the test alone. The same test, with a
sensitivity of 90 percent and a specificity of 90
percent in both groups of 1000 people, gives a
predictive value of only 8 percent where 10 people are
diseased, and 90 percent where 500 people are diseased.
At low prevalence most positives are false alarms, so
the predictive value depends on the prevalence. -/
def predictiveValuePercent (truePositive falsePositive : Nat) : Nat :=
  truePositive * 100 / (truePositive + falsePositive)

def lowPrevTruePositive : Nat := 9
def lowPrevFalseNegative : Nat := 1
def lowPrevTrueNegative : Nat := 891
def lowPrevFalsePositive : Nat := 99

def highPrevTruePositive : Nat := 450
def highPrevFalseNegative : Nat := 50
def highPrevTrueNegative : Nat := 450
def highPrevFalsePositive : Nat := 50

def lowPrevPredictiveValue : Nat :=
  predictiveValuePercent lowPrevTruePositive lowPrevFalsePositive

def highPrevPredictiveValue : Nat :=
  predictiveValuePercent highPrevTruePositive highPrevFalsePositive

theorem low_prev_predictive_value : lowPrevPredictiveValue = 8 := rfl
theorem high_prev_predictive_value :
    highPrevPredictiveValue = 90 := rfl
theorem same_test_same_sensitivity :
    sensitivityPercent lowPrevTruePositive lowPrevFalseNegative
      = sensitivityPercent highPrevTruePositive
          highPrevFalseNegative := rfl
theorem same_test_same_specificity :
    specificityPercent lowPrevTrueNegative lowPrevFalsePositive
      = specificityPercent highPrevTrueNegative
          highPrevFalsePositive := rfl
theorem predictive_value_depends_on_prevalence :
    lowPrevPredictiveValue < highPrevPredictiveValue := by decide
theorem predictive_value_at_most_100
    (truePositive falsePositive : Nat) :
    predictiveValuePercent truePositive falsePositive ≤ 100 := by
  unfold predictiveValuePercent
  apply Nat.div_le_of_le_mul
  omega
theorem low_prev_group_total :
    lowPrevTruePositive + lowPrevFalseNegative
      + lowPrevTrueNegative + lowPrevFalsePositive = 1000 := rfl
theorem high_prev_group_total :
    highPrevTruePositive + highPrevFalseNegative
      + highPrevTrueNegative + highPrevFalsePositive = 1000 := rfl
theorem prevalence_counts_differ :
    lowPrevTruePositive + lowPrevFalseNegative = 10 ∧
    highPrevTruePositive + highPrevFalseNegative = 500 := by decide

/-- Problem 34: Reference range central share.
A reference range for a healthy population is the central
95 percent of the values: it leaves out the lowest
2.5 percent and the highest 2.5 percent. Stated in parts
per thousand, each tail is 25 and the central share is
950, which is 95 percent. Of 1000 healthy people, 950
fall inside the range and 50 fall outside it, 25 at each
end. The central share is larger than both tails put
together. -/
def refRangeLowerTailPermille : Nat := 25
def refRangeUpperTailPermille : Nat := 25

def centralSharePermille : Nat :=
  1000 - refRangeLowerTailPermille - refRangeUpperTailPermille

def centralSharePercent : Nat := centralSharePermille / 10

def outsideSharePermille : Nat :=
  refRangeLowerTailPermille + refRangeUpperTailPermille

def inReferenceRangeCount (total : Nat) : Nat :=
  total * centralSharePermille / 1000

theorem central_share_value : centralSharePermille = 950 := rfl
theorem central_share_percent_value : centralSharePercent = 95 := rfl
theorem reference_tails_symmetric :
    refRangeLowerTailPermille = refRangeUpperTailPermille := rfl
theorem central_plus_tails_is_whole :
    centralSharePermille + outsideSharePermille = 1000 := rfl
theorem outside_share_value : outsideSharePermille = 50 := rfl
theorem central_share_positive : 0 < centralSharePermille := by decide
theorem in_range_in_1000 : inReferenceRangeCount 1000 = 950 := rfl
theorem central_share_above_tails :
    outsideSharePermille < centralSharePermille := by decide

/-- Problem 35: Blood pressure category order.
Blood pressure readings fall into categories in a fixed
order set by the systolic value: normal below 120,
elevated from 120 to 129, stage 1 hypertension from 130
to 139, and stage 2 hypertension at 140 and above. Each
category comes after the one before it, a reading of 110
is normal, a reading of 125 is elevated, a reading of
135 is stage 1, and a reading of 150 is stage 2. -/
inductive BloodPressureCategory where
  | normal | elevated | stage1 | stage2
  deriving DecidableEq, Repr

def bloodPressureCategories : List BloodPressureCategory :=
  [.normal, .elevated, .stage1, .stage2]

def bloodPressureCategoryPos : BloodPressureCategory → Nat
  | .normal => 0
  | .elevated => 1
  | .stage1 => 2
  | .stage2 => 3

def nextBloodPressureCategory :
    BloodPressureCategory → BloodPressureCategory
  | .normal => .elevated
  | .elevated => .stage1
  | .stage1 => .stage2
  | .stage2 => .stage2

def bloodPressureCategoryFor (systolic : Nat) :
    BloodPressureCategory :=
  if systolic < 120 then .normal
  else if systolic < 130 then .elevated
  else if systolic < 140 then .stage1
  else .stage2

theorem blood_pressure_categories_length :
    bloodPressureCategories.length = 4 := rfl
theorem blood_pressure_categories_start_normal :
    bloodPressureCategories.head? = some .normal := rfl
theorem normal_before_elevated :
    bloodPressureCategoryPos .normal
      < bloodPressureCategoryPos .elevated := by decide
theorem elevated_before_stage1 :
    bloodPressureCategoryPos .elevated
      < bloodPressureCategoryPos .stage1 := by decide
theorem stage1_before_stage2 :
    bloodPressureCategoryPos .stage1
      < bloodPressureCategoryPos .stage2 := by decide
theorem stage2_is_last_category :
    bloodPressureCategoryPos .normal
        < bloodPressureCategoryPos .stage2 ∧
    bloodPressureCategoryPos .elevated
        < bloodPressureCategoryPos .stage2 ∧
    bloodPressureCategoryPos .stage1
      < bloodPressureCategoryPos .stage2 := by decide
theorem normal_leads_to_elevated :
    nextBloodPressureCategory .normal = .elevated := rfl
theorem reading_110_is_normal :
    bloodPressureCategoryFor 110 = .normal := rfl
theorem reading_125_is_elevated :
    bloodPressureCategoryFor 125 = .elevated := rfl
theorem reading_135_is_stage1 :
    bloodPressureCategoryFor 135 = .stage1 := rfl
theorem reading_150_is_stage2 :
    bloodPressureCategoryFor 150 = .stage2 := rfl
theorem category_order_rises_with_reading :
    bloodPressureCategoryPos (bloodPressureCategoryFor 110)
      < bloodPressureCategoryPos (bloodPressureCategoryFor 150) := by
  decide

/-- Problem 36: Imaging contrast timing.
After a contrast injection, imaging phases occur at
fixed times: the arterial phase at about 30 seconds,
the portal venous phase at about 70 seconds, and the
delayed phase at about 180 seconds. The phases occur in
that order. The portal venous phase comes 40 seconds
after the arterial phase, and the delayed phase comes
110 seconds after the portal venous phase. -/
inductive ContrastPhase where
  | arterial | portalVenous | delayed
  deriving DecidableEq, Repr

def contrastPhases : List ContrastPhase :=
  [.arterial, .portalVenous, .delayed]

def contrastPhasePos : ContrastPhase → Nat
  | .arterial => 0
  | .portalVenous => 1
  | .delayed => 2

def contrastTimeSeconds : ContrastPhase → Nat
  | .arterial => 30
  | .portalVenous => 70
  | .delayed => 180

def nextContrastPhase : ContrastPhase → ContrastPhase
  | .arterial => .portalVenous
  | .portalVenous => .delayed
  | .delayed => .delayed

theorem contrast_phases_length : contrastPhases.length = 3 := rfl
theorem contrast_phases_start_at_arterial :
    contrastPhases.head? = some .arterial := rfl
theorem arterial_time_value :
    contrastTimeSeconds .arterial = 30 := rfl
theorem portal_venous_time_value :
    contrastTimeSeconds .portalVenous = 70 := rfl
theorem delayed_time_value :
    contrastTimeSeconds .delayed = 180 := rfl
theorem arterial_before_portal_venous :
    contrastPhasePos .arterial
      < contrastPhasePos .portalVenous ∧
    contrastTimeSeconds .arterial
      < contrastTimeSeconds .portalVenous := by decide
theorem portal_venous_before_delayed :
    contrastPhasePos .portalVenous
      < contrastPhasePos .delayed ∧
    contrastTimeSeconds .portalVenous
      < contrastTimeSeconds .delayed := by decide
theorem portal_gap_after_arterial :
    contrastTimeSeconds .portalVenous
      - contrastTimeSeconds .arterial = 40 := rfl
theorem delayed_gap_after_portal :
    contrastTimeSeconds .delayed
      - contrastTimeSeconds .portalVenous = 110 := rfl
theorem arterial_leads_to_portal_venous :
    nextContrastPhase .arterial = .portalVenous := rfl
theorem delayed_is_last_phase :
    contrastPhasePos .arterial < contrastPhasePos .delayed ∧
    contrastPhasePos .portalVenous
      < contrastPhasePos .delayed := by decide

/-- Problem 37: Random allocation balance.
A trial with one to one random allocation splits its
participants evenly between the treatment group and the
control group in expectation. Of 100 participants, 50
go to treatment and 50 go to control, so the imbalance
between the groups is 0. For any even total of twice n
participants, each group gets n, and the two group
counts always add back up to the total. -/
def treatmentAllocated (total : Nat) : Nat := total / 2

def controlAllocated (total : Nat) : Nat :=
  total - treatmentAllocated total

def allocationImbalance (total : Nat) : Nat :=
  (treatmentAllocated total - controlAllocated total)
    + (controlAllocated total - treatmentAllocated total)

def exampleTrialTotal : Nat := 100

theorem treatment_allocated_example :
    treatmentAllocated exampleTrialTotal = 50 := rfl
theorem control_allocated_example :
    controlAllocated exampleTrialTotal = 50 := rfl
theorem allocation_balanced_example :
    treatmentAllocated exampleTrialTotal
      = controlAllocated exampleTrialTotal := rfl
theorem allocation_imbalance_zero_example :
    allocationImbalance exampleTrialTotal = 0 := rfl
theorem allocation_counts_add_up (total : Nat) :
    treatmentAllocated total + controlAllocated total = total :=
  Nat.add_sub_cancel' (Nat.div_le_self total 2)
theorem even_total_splits_evenly (n : Nat) :
    treatmentAllocated (2 * n) = n ∧
    controlAllocated (2 * n) = n := by
  constructor
  · unfold treatmentAllocated
    omega
  · unfold controlAllocated treatmentAllocated
    omega
theorem even_total_has_zero_imbalance (n : Nat) :
    allocationImbalance (2 * n) = 0 := by
  unfold allocationImbalance
  rw [even_total_splits_evenly n |>.1, even_total_splits_evenly n |>.2]
  simp
theorem larger_trial_keeps_balance :
    treatmentAllocated 200 = 100 ∧
    controlAllocated 200 = 100 ∧
    allocationImbalance 200 = 0 := by decide

/-- Problem 38: Blinding removes a bias path.
Three parties in a trial can each open a path for bias
if they know the allocation: the participants, the care
providers, and the outcome assessors. An unblinded trial
leaves all 3 paths open. Single blinding blinds the
participants and leaves 2 paths open. Double blinding
also blinds the care providers and leaves 1 path open.
Triple blinding also blinds the assessors and leaves no
bias path open. Each added level of blinding removes a
bias path, and only triple blinding removes them all. -/
inductive BlindingLevel where
  | unblinded | singleBlind | doubleBlind | tripleBlind
  deriving DecidableEq, Repr

def blindingLevelPos : BlindingLevel → Nat
  | .unblinded => 0
  | .singleBlind => 1
  | .doubleBlind => 2
  | .tripleBlind => 3

def openBiasPaths : BlindingLevel → Nat
  | .unblinded => 3
  | .singleBlind => 2
  | .doubleBlind => 1
  | .tripleBlind => 0

def blockedBiasPaths (level : BlindingLevel) : Nat :=
  3 - openBiasPaths level

theorem unblinded_open_bias_paths :
    openBiasPaths .unblinded = 3 := rfl
theorem single_blind_open_bias_paths :
    openBiasPaths .singleBlind = 2 := rfl
theorem double_blind_open_bias_paths :
    openBiasPaths .doubleBlind = 1 := rfl
theorem triple_blind_removes_all_bias_paths :
    openBiasPaths .tripleBlind = 0 := rfl
theorem double_blind_removes_bias_paths :
    openBiasPaths .doubleBlind < openBiasPaths .unblinded := by decide
theorem each_blinding_level_removes_a_path :
    openBiasPaths .tripleBlind < openBiasPaths .doubleBlind ∧
    openBiasPaths .doubleBlind < openBiasPaths .singleBlind ∧
    openBiasPaths .singleBlind < openBiasPaths .unblinded := by decide
theorem triple_blind_blocks_all_paths :
    blockedBiasPaths .tripleBlind = 3 := rfl
theorem unblinded_blocks_no_paths :
    blockedBiasPaths .unblinded = 0 := rfl
theorem no_open_bias_iff_triple_blind (level : BlindingLevel) :
    openBiasPaths level = 0 ↔ level = .tripleBlind := by
  cases level <;> decide

/-- Problem 39: Sample size for an effect.
The sample size a trial needs grows as the effect it
looks for gets smaller. In this scaled rule the size is
10000 divided by the square of the effect size in
points: an effect of 10 points needs 100 participants,
an effect of 20 points needs 25, and an effect of
5 points needs 400. Halving the effect quadruples the
sample size, and a smaller effect always needs a larger
sample in these examples. -/
def sampleSizeForEffect (effectPoints : Nat) : Nat :=
  10000 / (effectPoints * effectPoints)

theorem sample_size_at_10 : sampleSizeForEffect 10 = 100 := rfl
theorem sample_size_at_5 : sampleSizeForEffect 5 = 400 := rfl
theorem sample_size_at_20 : sampleSizeForEffect 20 = 25 := rfl
theorem halving_effect_quadruples_sample :
    sampleSizeForEffect 5 = 4 * sampleSizeForEffect 10 := rfl
theorem doubling_effect_quarters_sample :
    sampleSizeForEffect 10 = 4 * sampleSizeForEffect 20 := rfl
theorem smaller_effect_needs_larger_sample :
    sampleSizeForEffect 10 < sampleSizeForEffect 5 ∧
    sampleSizeForEffect 20 < sampleSizeForEffect 10 := by decide
theorem sample_size_positive_at_10 :
    0 < sampleSizeForEffect 10 := by decide

/-- Problem 40: Confidence interval width rule.
A confidence interval gets narrower as the sample
grows: the width falls in proportion to the square
root of the sample size. Samples are stated here by
that square root, the root, and the sample size is
the root times itself. In this scaled rule the width
is 200 divided by the root: a sample of 25, root 5,
gives a width of 40 units, a sample of 100, root 10,
gives a width of 20 units, and a sample of 400,
root 20, gives a width of 10 units. Quadrupling the
sample halves the width, and a larger sample gives a
narrower interval. -/
def ciSampleForRoot (root : Nat) : Nat := root * root

def confidenceIntervalWidth (root : Nat) : Nat := 200 / root

theorem ci_sample_for_root_5 : ciSampleForRoot 5 = 25 := rfl
theorem ci_sample_for_root_10 : ciSampleForRoot 10 = 100 := rfl
theorem ci_sample_for_root_20 : ciSampleForRoot 20 = 400 := rfl
theorem ci_width_for_sample_25 : confidenceIntervalWidth 5 = 40 := rfl
theorem ci_width_for_sample_100 : confidenceIntervalWidth 10 = 20 := rfl
theorem ci_width_for_sample_400 : confidenceIntervalWidth 20 = 10 := rfl
theorem quadrupling_sample_halves_width :
    ciSampleForRoot 20 = 4 * ciSampleForRoot 10 ∧
    confidenceIntervalWidth 20 * 2 = confidenceIntervalWidth 10 ∧
    ciSampleForRoot 10 = 4 * ciSampleForRoot 5 ∧
    confidenceIntervalWidth 10 * 2 = confidenceIntervalWidth 5 := by
  decide
theorem larger_sample_narrower_interval :
    ciSampleForRoot 5 < ciSampleForRoot 10 ∧
    ciSampleForRoot 10 < ciSampleForRoot 20 ∧
    confidenceIntervalWidth 20 < confidenceIntervalWidth 10 ∧
    confidenceIntervalWidth 10 < confidenceIntervalWidth 5 := by decide
theorem ci_width_positive_for_sample_100 :
    0 < confidenceIntervalWidth 10 := by decide

/-- Problem 41: Limits of the p value.
A p value, stated here in thousandths, is compared
with the significance threshold of 50, which is 0.05:
a p value below the threshold counts as significant
and one at or above it does not. The p value says
nothing about the size of the effect. Two studies can
share the same p value of 40, which is significant,
while one has a small effect of 2 points and the
other has a large effect of 20 points, so the p value
alone does not determine the effect size. A smaller
p value still counts as significant whenever a larger
one does. -/
def significanceThresholdPermille : Nat := 50

def isSignificant (pPermille : Nat) : Bool :=
  pPermille < significanceThresholdPermille

def smallEffectStudyP : Nat := 40
def largeEffectStudyP : Nat := 40
def smallEffectSize : Nat := 2
def largeEffectSize : Nat := 20

theorem p_40_is_significant : isSignificant 40 = true := rfl
theorem p_at_threshold_not_significant :
    isSignificant significanceThresholdPermille = false := rfl
theorem p_200_not_significant : isSignificant 200 = false := rfl
theorem significant_iff_below_threshold (pPermille : Nat) :
    isSignificant pPermille = true
      ↔ pPermille < significanceThresholdPermille := by
  simp [isSignificant]
theorem same_p_different_effect :
    smallEffectStudyP = largeEffectStudyP ∧
    smallEffectSize ≠ largeEffectSize ∧
    isSignificant smallEffectStudyP = true ∧
    isSignificant largeEffectStudyP = true := by decide
theorem significant_monotone {a b : Nat} (h : a ≤ b)
    (hb : isSignificant b = true) : isSignificant a = true := by
  unfold isSignificant significanceThresholdPermille at *
  simp at *
  omega

/-- Problem 42: Survival curve step form.
A survival curve starts at 100 percent and falls in
steps. It stays flat between events and drops at each
event, and it never rises. In this scaled form each of
the first three events removes 20 percent and later
events remove nothing more, so the curve reads 100,
then 80, then 60, then 40, and then stays at 40. The
share who have died is 100 minus the share surviving,
so the two shares add back up to 100 at every step. -/
def survivalPercentAfterEvents (events : Nat) : Nat :=
  100 - min 60 (events * 20)

def deathsPercentAfterEvents (events : Nat) : Nat :=
  100 - survivalPercentAfterEvents events

def survivalStepValues : List Nat :=
  [survivalPercentAfterEvents 0, survivalPercentAfterEvents 1,
   survivalPercentAfterEvents 2, survivalPercentAfterEvents 3,
   survivalPercentAfterEvents 4]

theorem survival_starts_at_100 :
    survivalPercentAfterEvents 0 = 100 := rfl
theorem survival_step_values :
    survivalStepValues = [100, 80, 60, 40, 40] := rfl
theorem survival_after_one_event :
    survivalPercentAfterEvents 1 = 80 := rfl
theorem survival_after_two_events :
    survivalPercentAfterEvents 2 = 60 := rfl
theorem survival_flat_after_third_event :
    survivalPercentAfterEvents 3 = 40 ∧
    survivalPercentAfterEvents 10 = 40 := by decide
theorem survival_never_above_100 (events : Nat) :
    survivalPercentAfterEvents events ≤ 100 :=
  Nat.sub_le _ _
theorem survival_never_rises {a b : Nat} (h : a ≤ b) :
    survivalPercentAfterEvents b
      ≤ survivalPercentAfterEvents a := by
  unfold survivalPercentAfterEvents
  omega
theorem deaths_after_two_events :
    deathsPercentAfterEvents 2 = 40 := rfl
theorem survival_and_deaths_add_to_100 (events : Nat) :
    survivalPercentAfterEvents events
      + deathsPercentAfterEvents events = 100 := by
  unfold deathsPercentAfterEvents
  have h := survival_never_above_100 events
  omega

/-- Problem 43: Number needed to treat.
The number needed to treat is set by the absolute risk
reduction: how many fewer people, out of 100, have the
event on treatment than on control. Here the event rate
is 20 percent on control and 10 percent on treatment,
so the reduction is 10 percent and the number needed
to treat is 100 divided by 10, which is 10: treat 10
people to prevent one event. A larger reduction needs
fewer people treated, and no reduction means the
treatment prevents no events in this count. -/
def controlEventPercent : Nat := 20
def treatmentEventPercent : Nat := 10

def absoluteRiskReductionPercent
    (controlPercent treatmentPercent : Nat) : Nat :=
  controlPercent - treatmentPercent

def numberNeededToTreat (reductionPercent : Nat) : Nat :=
  100 / reductionPercent

def exampleRiskReduction : Nat :=
  absoluteRiskReductionPercent controlEventPercent
    treatmentEventPercent

def exampleNumberNeededToTreat : Nat :=
  numberNeededToTreat exampleRiskReduction

theorem risk_reduction_value : exampleRiskReduction = 10 := rfl
theorem number_needed_to_treat_value :
    exampleNumberNeededToTreat = 10 := rfl
theorem nnt_times_reduction_is_100 :
    exampleNumberNeededToTreat * exampleRiskReduction = 100 := rfl
theorem treatment_lowers_event_rate :
    treatmentEventPercent < controlEventPercent := by decide
theorem larger_reduction_smaller_nnt :
    numberNeededToTreat 20 < numberNeededToTreat 10 ∧
    numberNeededToTreat 10 < numberNeededToTreat 5 := by decide
theorem no_reduction_no_events_prevented :
    absoluteRiskReductionPercent 10 10 = 0 := rfl
theorem reduction_at_most_control
    (controlPercent treatmentPercent : Nat) :
    absoluteRiskReductionPercent controlPercent treatmentPercent
      ≤ controlPercent :=
  Nat.sub_le _ _

/-- Problem 44: Incidence and prevalence counts.
Incidence counts new cases in a period. Prevalence
counts everyone who has the condition at a point: the
cases already there, plus the new cases, minus those
who recovered and those who died. A group with 100
existing cases, 20 new cases, 10 recoveries, and 5
deaths has a prevalence count of 105. The incidence
rate here is stated per thousand people: 20 new cases
in a population of 1000 give a rate of 20 per thousand,
and the rate is never above 1000 per thousand. -/
def incidencePerMille (newCases population : Nat) : Nat :=
  newCases * 1000 / population

def prevalenceCount
    (existing newCases recovered died : Nat) : Nat :=
  existing + newCases - recovered - died

def examplePrevalenceCount : Nat := prevalenceCount 100 20 10 5

theorem incidence_example_value :
    incidencePerMille 20 1000 = 20 := rfl
theorem incidence_zero_new_cases (population : Nat) :
    incidencePerMille 0 population = 0 := by
  simp [incidencePerMille]
theorem incidence_at_most_1000_per_mille
    {newCases population : Nat} (h : newCases ≤ population) :
    incidencePerMille newCases population ≤ 1000 := by
  unfold incidencePerMille
  apply Nat.div_le_of_le_mul
  omega
theorem prevalence_example_value :
    examplePrevalenceCount = 105 := rfl
theorem prevalence_counts_add_back
    {existing newCases recovered died : Nat}
    (h : recovered + died ≤ existing + newCases) :
    prevalenceCount existing newCases recovered died
        + recovered + died
      = existing + newCases := by
  unfold prevalenceCount
  omega
theorem prevalence_with_no_changes :
    prevalenceCount 100 0 0 0 = 100 := rfl
theorem new_cases_add_to_prevalence (existing newCases : Nat) :
    prevalenceCount existing newCases 0 0
      = existing + newCases := by
  unfold prevalenceCount
  omega
theorem prevalence_positive_example :
    0 < examplePrevalenceCount := by decide

/-- Problem 45: Screening lead time bias.
Screening finds a disease earlier, so survival counted
from diagnosis looks longer even when screening does
not change when the person dies. Here screening gives
a diagnosis at age 57 and usual care gives a diagnosis
at age 60, a lead time of 3 years, and the person dies
at age 65 in both cases. Survival from diagnosis reads
8 years with screening and 5 years without it, and the
whole gap of 3 years is the lead time: the death age is
the same, so the extra years are earlier detection,
not longer life. -/
def screenDiagnosisAge : Nat := 57
def clinicalDiagnosisAge : Nat := 60
def screenedDeathAge : Nat := 65
def unscreenedDeathAge : Nat := 65

def leadTimeYears (clinicalAge screenAge : Nat) : Nat :=
  clinicalAge - screenAge

def apparentSurvivalYears (deathAge diagnosisAge : Nat) : Nat :=
  deathAge - diagnosisAge

def exampleLeadTime : Nat :=
  leadTimeYears clinicalDiagnosisAge screenDiagnosisAge

theorem lead_time_value : exampleLeadTime = 3 := rfl
theorem survival_after_clinical_diagnosis :
    apparentSurvivalYears unscreenedDeathAge
      clinicalDiagnosisAge = 5 := rfl
theorem survival_after_screen_diagnosis :
    apparentSurvivalYears screenedDeathAge
      screenDiagnosisAge = 8 := rfl
theorem screening_gap_is_lead_time :
    apparentSurvivalYears screenedDeathAge screenDiagnosisAge
      = apparentSurvivalYears unscreenedDeathAge
          clinicalDiagnosisAge + exampleLeadTime := rfl
theorem death_age_unchanged_by_screening :
    screenedDeathAge = unscreenedDeathAge := rfl
theorem lead_time_positive_example :
    0 < exampleLeadTime := by decide
theorem no_lead_time_when_same_age (age : Nat) :
    leadTimeYears age age = 0 := Nat.sub_self age
theorem lead_time_explains_gap_in_general
    {screenAge clinicalAge deathAge : Nat}
    (h1 : screenAge ≤ clinicalAge) (h2 : clinicalAge ≤ deathAge) :
    apparentSurvivalYears deathAge screenAge
      = apparentSurvivalYears deathAge clinicalAge
        + leadTimeYears clinicalAge screenAge := by
  unfold apparentSurvivalYears leadTimeYears
  omega

/-- Problem 46: Risk ratio from a two-by-two table.
A two-by-two table splits a group by exposure and by
outcome. The risk in each row is the cases divided by
the row total, stated here as a percent, and the risk
ratio is the exposed risk divided by the unexposed
risk. In this table 20 of 100 exposed people and 10 of
100 unexposed people develop the outcome, so the risks
are 20 percent and 10 percent and the risk ratio is 2:
the exposed group has twice the risk. Equal risks give
a risk ratio of 1, stated here times 100 as 100. -/
def riskPercent (cases total : Nat) : Nat :=
  cases * 100 / total

def exposedCases : Nat := 20
def exposedTotal : Nat := 100
def unexposedCases : Nat := 10
def unexposedTotal : Nat := 100

def exposedRiskPercent : Nat :=
  riskPercent exposedCases exposedTotal

def unexposedRiskPercent : Nat :=
  riskPercent unexposedCases unexposedTotal

def riskRatioTimes100 (exposedRisk unexposedRisk : Nat) : Nat :=
  exposedRisk * 100 / unexposedRisk

def exampleRiskRatioTimes100 : Nat :=
  riskRatioTimes100 exposedRiskPercent unexposedRiskPercent

theorem exposed_risk_value : exposedRiskPercent = 20 := rfl
theorem unexposed_risk_value : unexposedRiskPercent = 10 := rfl
theorem exposed_risk_double_unexposed :
    exposedRiskPercent = 2 * unexposedRiskPercent := rfl
theorem risk_ratio_value : exampleRiskRatioTimes100 = 200 := rfl
theorem risk_ratio_means_double_risk :
    exampleRiskRatioTimes100 = 2 * 100 := rfl
theorem equal_risks_ratio_is_one (risk : Nat) (h : 0 < risk) :
    riskRatioTimes100 risk risk = 100 := by
  unfold riskRatioTimes100
  exact Nat.mul_div_cancel_left 100 h
theorem higher_risk_ratio_above_one :
    100 < exampleRiskRatioTimes100 := by decide
theorem two_by_two_table_total :
    exposedTotal + unexposedTotal = 200 ∧
    exposedCases + unexposedCases = 30 := by decide

/-- Problem 47: Vaccine coverage threshold.
A vaccine programme protects a population directly and
also cuts spread, so above a coverage threshold each
case infects fewer than one other person on average.
For a disease with basic reproduction number 5, the
threshold coverage is 80 percent: the scaled effective
reproduction number, 5 times the share not covered
times 100, is 100 at the threshold, below 100 above
it, and above 100 below it. Of 1000 people, 800 must
be vaccinated to reach the threshold, and at full
coverage the scaled effective number is 0. -/
def vaccineReproductionNumber : Nat := 5
def vaccineThresholdPercent : Nat := 80

def vaccineEffectiveRScaled (coveragePercent : Nat) : Nat :=
  vaccineReproductionNumber * (100 - coveragePercent)

def vaccineNeeded (population : Nat) : Nat :=
  population * vaccineThresholdPercent / 100

theorem vaccine_threshold_value : vaccineThresholdPercent = 80 := rfl
theorem at_vaccine_threshold_effective_r_is_one :
    vaccineEffectiveRScaled vaccineThresholdPercent = 100 := rfl
theorem above_vaccine_threshold_spread_dies :
    vaccineEffectiveRScaled 90 = 50 ∧
    vaccineEffectiveRScaled 90 < 100 := by decide
theorem below_vaccine_threshold_spread_grows :
    vaccineEffectiveRScaled 50 = 250 ∧
    100 < vaccineEffectiveRScaled 50 := by decide
theorem vaccine_needed_in_1000 : vaccineNeeded 1000 = 800 := rfl
theorem full_vaccine_coverage_stops_spread :
    vaccineEffectiveRScaled 100 = 0 := rfl
theorem vaccine_threshold_above_herd_example :
    herdThresholdPercent < vaccineThresholdPercent := by decide

/-- Problem 48: Nutrition deficiency signs.
Each classic nutrient deficiency has a characteristic
sign. Vitamin C deficiency gives scurvy, vitamin D
deficiency gives rickets, iron deficiency gives
anaemia, iodine deficiency gives goitre, and vitamin A
deficiency gives night blindness. The five nutrients
have five different signs, so the sign points back to
the nutrient that is missing. -/
inductive Nutrient where
  | vitaminC | vitaminD | iron | iodine | vitaminA
  deriving DecidableEq, Repr

inductive DeficiencySign where
  | scurvy | rickets | anaemia | goitre | nightBlindness
  deriving DecidableEq, Repr

def signOf : Nutrient → DeficiencySign
  | .vitaminC => .scurvy
  | .vitaminD => .rickets
  | .iron => .anaemia
  | .iodine => .goitre
  | .vitaminA => .nightBlindness

def allNutrients : List Nutrient :=
  [.vitaminC, .vitaminD, .iron, .iodine, .vitaminA]

def allDeficiencySigns : List DeficiencySign :=
  allNutrients.map signOf

theorem nutrients_count : allNutrients.length = 5 := rfl
theorem deficiency_signs_count :
    allDeficiencySigns.length = 5 := rfl
theorem vitamin_c_deficiency_is_scurvy :
    signOf .vitaminC = .scurvy := rfl
theorem vitamin_d_deficiency_is_rickets :
    signOf .vitaminD = .rickets := rfl
theorem iron_deficiency_is_anaemia :
    signOf .iron = .anaemia := rfl
theorem iodine_deficiency_is_goitre :
    signOf .iodine = .goitre := rfl
theorem vitamin_a_deficiency_is_night_blindness :
    signOf .vitaminA = .nightBlindness := rfl
theorem deficiency_signs_all_differ :
    signOf .vitaminC ≠ signOf .vitaminD ∧
    signOf .vitaminC ≠ signOf .iron ∧
    signOf .vitaminD ≠ signOf .iodine ∧
    signOf .iron ≠ signOf .vitaminA ∧
    signOf .iodine ≠ signOf .vitaminA := by decide

/-- Problem 49: Genetic disease risk from parents.
For a recessive condition, a child is affected only
when both parents pass on the faulty copy. Two carrier
parents give, out of every 4 children on average, 1
affected child, 2 carrier children, and 1 child with
two working copies: an affected risk of 25 percent
and a carrier risk of 50 percent. Two affected parents
give an affected risk of 100 percent, an affected
parent and a carrier give 50 percent, and a carrier
with a clear parent gives no affected children. The
three outcome shares for two carriers add to 100. -/
inductive ParentGenotype where
  | clear | carrier | affected
  deriving DecidableEq, Repr

def affectedRiskPercent : ParentGenotype → ParentGenotype → Nat
  | .affected, .affected => 100
  | .affected, .carrier => 50
  | .carrier, .affected => 50
  | .carrier, .carrier => 25
  | _, _ => 0

def carrierRiskPercent : ParentGenotype → ParentGenotype → Nat
  | .carrier, .carrier => 50
  | .affected, .clear => 100
  | .clear, .affected => 100
  | .carrier, .clear => 50
  | .clear, .carrier => 50
  | .affected, .carrier => 50
  | .carrier, .affected => 50
  | _, _ => 0

def clearRiskPercent (mother father : ParentGenotype) : Nat :=
  100 - affectedRiskPercent mother father
    - carrierRiskPercent mother father

def punnettAffectedCount : Nat := 1
def punnettCarrierCount : Nat := 2
def punnettClearCount : Nat := 1

theorem two_carriers_affected_risk_25 :
    affectedRiskPercent .carrier .carrier = 25 := rfl
theorem two_carriers_carrier_risk_50 :
    carrierRiskPercent .carrier .carrier = 50 := rfl
theorem two_carriers_clear_risk_25 :
    clearRiskPercent .carrier .carrier = 25 := rfl
theorem two_carriers_risks_add_to_100 :
    affectedRiskPercent .carrier .carrier
      + carrierRiskPercent .carrier .carrier
      + clearRiskPercent .carrier .carrier = 100 := rfl
theorem punnett_counts_add_to_four :
    punnettAffectedCount + punnettCarrierCount
      + punnettClearCount = 4 := rfl
theorem punnett_affected_share_matches_risk :
    punnettAffectedCount * 100 / 4
      = affectedRiskPercent .carrier .carrier := rfl
theorem two_affected_affected_risk_100 :
    affectedRiskPercent .affected .affected = 100 := rfl
theorem affected_and_carrier_risk_50 :
    affectedRiskPercent .affected .carrier = 50 ∧
    affectedRiskPercent .carrier .affected = 50 := by decide
theorem carrier_and_clear_no_affected :
    affectedRiskPercent .carrier .clear = 0 ∧
    affectedRiskPercent .clear .carrier = 0 ∧
    carrierRiskPercent .carrier .clear = 50 := by decide
theorem affected_risk_never_above_100
    (mother father : ParentGenotype) :
    affectedRiskPercent mother father ≤ 100 := by
  cases mother <;> cases father <;> decide

/-- Problem 50: Prevention cost per case avoided.
The cost of a prevention programme per case avoided is
the total cost divided by the number of cases avoided.
A programme that costs 100000 units and avoids 200
cases costs 500 units per case avoided, and the per
case cost times the cases avoided gives back the total
cost. Avoiding more cases at the same total cost lowers
the cost per case, and doubling the total cost at the
same number of cases doubles the cost per case. -/
def costPerCaseAvoided (totalCost casesAvoided : Nat) : Nat :=
  totalCost / casesAvoided

def preventionTotalCost : Nat := 100000
def preventionCasesAvoided : Nat := 200

def exampleCostPerCaseAvoided : Nat :=
  costPerCaseAvoided preventionTotalCost preventionCasesAvoided

theorem cost_per_case_value :
    exampleCostPerCaseAvoided = 500 := rfl
theorem cost_per_case_recovers_total :
    exampleCostPerCaseAvoided * preventionCasesAvoided
      = preventionTotalCost := rfl
theorem more_cases_lower_cost_per_case :
    costPerCaseAvoided preventionTotalCost 400 = 250 ∧
    costPerCaseAvoided preventionTotalCost 400
      < exampleCostPerCaseAvoided := by decide
theorem doubling_cost_doubles_cost_per_case :
    costPerCaseAvoided (2 * preventionTotalCost)
        preventionCasesAvoided
      = 2 * exampleCostPerCaseAvoided := rfl
theorem cost_per_case_recovers_in_general
    (perCase casesAvoided : Nat) (h : 0 < casesAvoided) :
    costPerCaseAvoided (perCase * casesAvoided) casesAvoided
      = perCase := by
  unfold costPerCaseAvoided
  rw [Nat.mul_comm]
  exact Nat.mul_div_cancel_left perCase h
theorem zero_cases_cost_per_case_zero :
    costPerCaseAvoided preventionTotalCost 0 = 0 := rfl

end Medicine.Core
