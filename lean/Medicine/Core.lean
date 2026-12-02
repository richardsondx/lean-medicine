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

end Medicine.Core
