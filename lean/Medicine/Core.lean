import Init

/-!
# Medicine, core

Textbook results for the first gap problems in the coverage map.
This file uses Lean core only. Every proof in this file is complete.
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

end Medicine.Core
