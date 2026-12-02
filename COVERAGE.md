# Coverage, Medicine, to Mathlib Standard
Date: 2 Dec 2026.
Repo proposed: richardsondx/lean-medicine.
Rule: a claim needs a definition before Lean can check it.
Rule: phases run in order: floor, core, then advanced.

## Boundary owner decisions for this field
- Owns: physiology as applied to care, pharmacology, diagnosis logic, trial statistics. Watches: biology and neuroscience for base mechanisms.
- Biology owns genes and cells. Neuroscience owns brain mechanisms. Ecology owns population spread in wild and human systems jointly, with medicine as owner for human disease counts.
- PROGRAM.md holds the full map. This file follows that map.

## What exists today, honest note
- Mathlib holds statistics and probability that trials and tests need. Biology and chemistry floors in this program supply its base facts. No checked broad medicine library was verified in this run. Clinical software outside Lean exists, and it is not a proof library. This library states and checks claims. It gives no medical advice.
- Items marked unverified need a live check before any claim.
- This run did no web check and no Lean build.

## Floor: definitions that must exist first
- Organ, tissue, and system types.
- Dose, concentration, and clearance units.
- Test sensitivity and specificity definitions.
- Risk, odds, and incidence definitions.
- Physiology state variables and normal ranges.
- Drug action as a dose response function.
- Trial arm, outcome, and estimator types.
- Infection spread terms shared with ecology.

## Coverage tree, in dependency order
- Part 1: Human anatomy and organ systems.
- Part 2: Physiology: circulation, breathing, nerves.
- Part 3: Homeostasis and control loops.
- Part 4: Pathology and disease mechanisms.
- Part 5: Infection and immune response.
- Part 6: Pharmacology: dose, action, and clearance.
- Part 7: Clinical measurement and reference ranges.
- Part 8: Diagnosis logic and test accuracy.
- Part 9: Trial design and evidence statistics.
- Part 10: Epidemiology interfaces, owned with ecology.
- Part 11: Nutrition and metabolic health.
- Part 12: Genetic disease, owned with biology.
- Part 13: Mental health interfaces, owned with neuroscience.
- Part 14: Public health and prevention accounting.

## Phases
- Floor phase: the floor list above, plus units and basic lemmas.
- Floor phase ends when sample claims state and check in Lean.
- Core phase: parts 1 to 8 of the tree, with textbook level theorems.
- Core phase ends when each part holds definitions and main results.
- Advanced phase: parts 9 to 14, plus research level results.
- Advanced phase ends at no fixed date. Health bounds govern it.
- Each phase needs CI green, sorry 0, and the axiom check green.

## Dependency note
- This library depends on: lean-biology, lean-chemistry, lean-neuroscience, Mathlib statistics.
- A floor file may not import a later phase file.
- A shared topic imports from its owning repo only, after that repo exists.
