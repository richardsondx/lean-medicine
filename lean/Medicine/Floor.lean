import Init

/-!
# Medicine, floor

This file states the first definitions for this field.
A claim in this field can be stated in Lean only after these definitions exist.
This file uses Lean core only. Every proof in this file is complete.
-/

namespace Medicine.Floor

inductive TestResult where
  | positive | negative
  deriving DecidableEq, Repr

/-- A count of test outcomes in one study group. -/
structure OutcomeCounts where
  truePositive : Nat
  falseNegative : Nat
  trueNegative : Nat
  falsePositive : Nat
  deriving DecidableEq, Repr

/-- The total number of outcomes counted. -/
def OutcomeCounts.total (c : OutcomeCounts) : Nat :=
  c.truePositive + c.falseNegative + c.trueNegative + c.falsePositive

theorem total_empty : OutcomeCounts.total { truePositive := 0, falseNegative := 0, trueNegative := 0, falsePositive := 0 } = 0 := rfl

end Medicine.Floor
