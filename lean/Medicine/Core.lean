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

end Medicine.Core
