# Lean formalization

This Lean 4.36.0 project formalizes 13 principal results of Haibo Lu's *Minimax state peaks in adaptive control*. The [paper](../reproduction/output/pdf/complete.pdf) and [main README](../README.md) state the mathematical results.

The model in [Statement.lean](Statement.lean) fixes a deterministic history policy before taking the supremum over a single unknown plant and an entire legal disturbance sequence. The initial and terminal states count.

## Verified targets

All targets below have passed official verification using Lean, Con-Ron and NanoDa. Each comparator configuration specifies the exact declarations, challenge module, solution module and three permitted standard axioms.

| Group | Declarations in `StatePeaks.Target` | Exact configuration |
| --- | --- | --- |
| Fixed dimension | `fixedBounds`, `fixedLimits`, `fixedOrder` | [fixed.json](comparators/fixed.json) |
| Joint growth | `joint` | [joint.json](comparators/joint.json) |
| Horizon | `horizonComparison`, `effectiveLimit` | [horizon.json](comparators/horizon.json) |
| Correction | `oneCorrection` | [correction.json](comparators/correction.json) |
| Planar initial | `planeAttack`, `start` | [plane-initial.json](comparators/plane-initial.json) |
| Planar value and storage | `plane`, `firstActions`, `storage`, `branches` | [plane-storage.json](comparators/plane-storage.json) |

[Official CI](https://github.com/h-lu/adaptive-control-minimax-state-peaks/actions/workflows/lean.yml) · [Standard challenge](PeakReview/Challenge.lean) · [Planar challenge](PeakReview/PlanarChallenge.lean) · [Final planar solution](PeakReview/PlaneStorage/Solution.lean)

## Reproduce

Dependencies and the Lean toolchain are pinned. The unified CI workflow runs the six comparator groups on the repository's source revision. For a local Lean build, use the challenge and solution modules specified in the corresponding configuration.

The source includes the exact integer certificate inputs and their kernel-checked proofs; it does not rely on an external certificate table or historical compiled proof object.

Original Lean code: [Apache-2.0](LICENSE); see [NOTICE](NOTICE) for attribution.
