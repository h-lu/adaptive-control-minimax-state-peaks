# Minimax state peaks in adaptive control

This directory is an independent source candidate for the December 27, 2026 paper by Haibo Lu. It covers the 145 statements of the frozen Lean project. It has not completed a cold rebuild or Palomar verification. It is not a release.

## Reading the results

The documented model in [Statement.lean](Statement.lean) fixes a deterministic history policy before taking the supremum over a single unknown plant and an entire legal disturbance sequence. The initial and terminal states count. Search for `def Claim.` to read the exact propositions, with the surrounding definitions and explanatory comments.

The results concern the planar minimax peak and the available first actions, one correction and bounded storage, bounds and algebraic limits in fixed dimension, joint growth in dimension and radius, and comparison with a finite game. The reference theorem concerns continuity and an optimal selector on posterior row sets. Each certificate is a separate target with its stated quantifiers. In particular, the two Appendix E tree results demand success on every one of 12 mixed roots at depth 120 and 32 terminal roots at depth 144.

[PeakReview/Challenge.lean](PeakReview/Challenge.lean) restates the definitions and targets using scoped notation and Lean section variables. The one-line `thm` macro spells out the standard Challenge stub. Each target is compared under its full name in [comparator.json](comparator.json). The [Solution](PeakReview/Solution.lean) imports all 62 groups over the original Statement. Its import graph excludes the Challenge.

## Representation of the certificates

* [PeakInputs.lean](PeakInputs.lean) proposes the nine integer columns of each packed batch. The layout points to slices of earlier contracted children. Lake precompiles the Lean proposal code. Each generated value is an ordinary constructor containing natural literals. The corresponding proof calls the original kernel-reduced tests, including the checks of the successor batches. The generator supplies no proofs.
* [AtlasLiteral.lean](PeakReview/Proofs/AtlasLiteral.lean) decodes the finite dual trees in the Atlas data files. Their tests and joins use the original checking lemmas. Each cut is represented, with both subtrees. The stored row frequencies and repeated coefficients serve only to encode the integers.
* The rest of the proof, including the mixed tree computations, is in the original Lean sources. Building does not read a scientific program, an external certificate table, the previous author's workspace, a result archive or a historical proof object.

## Local build targets

Lean 4.36.0 and the exact package revisions are pinned. In a separate working checkout with the dependencies available, run

```sh
lake --no-cache build PeakReview.Challenge
lake --no-cache build PeakReview.Solution
```

The default Lake target only builds Statement. The complete proof is large in compiled form even though its source is compact. A local Lean build does not establish acceptance by protected Comparator or the prescribed independent kernels. The independent diagnostic for one terminal root encountered a reduction fuel limit in the local con-ron build. No alternate checker settings are required or suggested.
