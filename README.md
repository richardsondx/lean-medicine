# lean-medicine

[![Lean](https://github.com/richardsondx/lean-medicine/actions/workflows/lean.yml/badge.svg)](https://github.com/richardsondx/lean-medicine/actions/workflows/lean.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](https://opensource.org/licenses/MIT)

Medicine in Lean: checked definitions for doses, tests, risk, and trials. This library states and checks claims. It gives no medical advice.

## Where it sits

| **UPSTREAM** · [Mathlib](https://github.com/leanprover-community/mathlib4) ↑ |
| --- |
| Mathlib gives the base: probability and statistics. This library builds on that base. |
| **THIS PROGRAM** · [Science in Lean](https://github.com/richardsondx/science-in-lean) |
| This library is one of the nine libraries of Science in Lean. The floor of medicine comes first. |
| **ADJACENT** · [Physics in Lean](https://github.com/richardsondx/physics-in-lean) → · [Physlib](https://github.com/leanprover-community/physlib) → · [CSLib](https://github.com/leanprover/cslib) → · [lean-neuroscience](https://github.com/richardsondx/lean-neuroscience) → · [lean-biology](https://github.com/richardsondx/lean-biology) → |
| Physics in Lean, Physlib, and CSLib cover physics and computer science. Neuroscience owns brain mechanisms, medicine owns care and treatment. This library is separate from all of them. It builds the checked layer for doses, tests, risk, and trials. |

## Coverage

Medicine in Lean libraries: 1. This repo is the first library for this field in this program.

The chart sorts the 50 bench problems for medicine, in 7 subfields. Each problem sits in exactly one set.

- Medicine in Lean covers: 37 problems.
- Other Lean work covers: 0 problems.
- Neither covers (the gap): 13 problems.

Who the other work is: no other Lean project was found for this field.

![Coverage chart: Medicine in Lean, other Lean work, and the gap](docs/coverage-chart.png)

Rule: ours means a landed library in this repo states the bench task or a recorded form of that task's class. The bench is ours: no external bench exists for this field. Full list: docs/coverage-map.md. Each problem in docs/coverage-map.md names its source.
## Part of Science in Lean

This project is part of [Science in Lean](https://github.com/richardsondx/science-in-lean). Science in Lean builds the Lean libraries that the sciences need. Lean checks every definition in the program.

## Phases

- Floor: the first definitions, so a claim in this field can be stated in Lean.
- Core: the main textbook results for each part of the coverage tree.
- Advanced: research level results, with no fixed end date.

The full phase list sits in [COVERAGE.md](COVERAGE.md).

## Charter

Steward maintains this repo under [CHARTER.md](CHARTER.md). The charter sets the health bounds: CI green, sorry count 0, and axioms inside the allowlist only.

## License

MIT. See [LICENSE](LICENSE).
