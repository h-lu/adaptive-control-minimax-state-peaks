# Source-to-article concordance

The source is *Minimax state peaks for an unknown constant matrix*, Haibo Lu, 26 December 2026, 73 pages. Its [manifest](reference/serial.sha256) identifies the precise version. The original PDF has SHA-256 `aa2041a74236a96d0501339c05cbda2c2c08c2eb6f0760d28ecdaa900fa06cdd`. The present edition of *Minimax state peaks in adaptive control* is dated 27 December 2026. The original source, the intermediate 74-page edition, R1, R2 and this revision report the same research.

The [complete index](output/concordance.tsv) gives all 196 source labels, comprising 38 formal results and constructions, 144 equations and 14 section labels. It also records all 230 current labels. Two extra rows in the table route old section labels to results already listed. The old and new source coordinates refer to their respective `paper/` directories. The volume and joined page numbers refer to the two presentations of the **new** text. An empty source field marks an additional destination. Different source references can point to the same destination. [Original locators](reference/labels.tsv) were taken from the auxiliary file for the matching source PDF and the corresponding lines of TeX. The current columns are generated at compilation.

The [intermediate index](reference/mainline.tsv) belongs to the [earlier 76-file edition](reference/mainline.sha256). The [comparison](output/mainline-map.tsv) accounts for every one of its 212 destinations by key, number, volume, page and TeX location. R1 added eight subsection links identifying §§3.1, 6.1, B.2, B.5, C.1, C.3, D.4 and E.4. All existing result and equation numbers in that edition are preserved.

The [R1 index](reference/r1.tsv) comes from the [76-page revision](reference/r1.sha256). The [R1 to final comparison](output/r1-map.tsv) retains all 220 numbers and volume assignments. The ten destinations added in R2 are §§B.1, E.2 and F.3, Tables 1–2 in Appendix D and (E.15)–(E.19).

The [R2 index](reference/r2.tsv) corresponds to the [78-page manuscript](reference/r2.sha256). The [R2 to final comparison](output/r2-map.tsv) gives both sets of source lines and pages for all 230 labels. Every number and volume assignment is preserved. The new unnumbered tables appear on [joined page 47](output/pdf/complete.pdf#page=47) and [joined page 63](output/pdf/complete.pdf#page=63).

## All 38 original statements and constructions

Each new number links to the relevant PDF page. Lettered numbers refer to the supporting proofs. Statements can have several proof locations, especially the two introductory theorems.

### The three principal statements in the source

| Original | Current | TeX | Content and proof location |
|---|---|---|---|
| Theorem 1.1 (p. 2) | [Theorem 1.2](output/pdf/article.pdf#page=2) | [introduction.tex:55](paper/introduction.tex#L55) | The planar value, both midpoint laws, at most one correction per path, all optimal first actions and bounded storage. The proof now occupies §§2–5 and Appendices B–E. |
| Theorem 1.2 (p. 3) | [Theorem 1.3](output/pdf/article.pdf#page=3) | [introduction.tex:123](paper/introduction.tex#L123) | Both fixed-dimensional growth orders. The sharp upper estimate is (8.1), the three-dimensional lower bound is Proposition 8.5 and the limit is in Theorem 7.2. |
| Theorem 1.3 (p. 4) | [Theorem 6.2](output/pdf/article.pdf#page=25) | [minors.tex:149](paper/minors.tex#L149) | Three ranges for the logarithm with absolute constants. The projection policy and grouping argument are together in §6. The Gaussian argument is in G. |

### The plane

| Original | Current | TeX | Content and proof location |
|---|---|---|---|
| Proposition 2.1 (p. 6) | [Proposition 2.1](output/pdf/article.pdf#page=5) | [three-steps.tex:31](paper/three-steps.tex#L31) | The corner restrictions and the lower bound through the third state now share one family of pairs. The upper bound is (2.6). |
| Lemma 2.2 (p. 7) | [Lemma 4.2](output/pdf/article.pdf#page=13) | [coefficient.tex:120](paper/coefficient.tex#L120) | The two estimates for the size of a component in terms of the transverse coefficient radius. |
| Construction 2.3 (p. 8) | [Construction 4.4](output/pdf/article.pdf#page=14) | [coefficient.tex:234](paper/coefficient.tex#L234) | The magnitude order, trigger and signed shift in (4.10)–(4.12) are used at most once per path. Subsequent updates subtract the action taken. |
| Lemma 2.4 (p. 8) | [Lemma 4.5](output/pdf/article.pdf#page=14) | [coefficient.tex:259](paper/coefficient.tex#L259) | The excess in the uncorrected invariant. Appendix B includes the equality analysis at the algebraic threshold. |
| Proposition 2.5 (p. 11) | [Proposition 4.1](output/pdf/article.pdf#page=11) | [coefficient.tex:35](paper/coefficient.tex#L35) | Fourth-state example for coefficient centering, with the same two ranges of the parameter. |
| Lemma 2.6 (p. 12) | [Lemma 3.1](output/pdf/article.pdf#page=7) | [prediction.tex:60](paper/prediction.tex#L60) | Determinant estimate for two normalized row sets augmented by disturbances. |
| Proposition 2.7 (p. 13) | [Proposition 3.2](output/pdf/article.pdf#page=8) | [prediction.tex:112](paper/prediction.tex#L112) | The three-action bound (3.3) with a common enclosing parallelogram, including the use of a large past state. |
| Proposition 2.8 (p. 14) | [Proposition 3.3](output/pdf/article.pdf#page=9) | [prediction.tex:196](paper/prediction.tex#L196) | Sharp analytic upper bound for functional centering. The matching limiting family is (3.1). |
| Lemma 3.1 (p. 18) | [Lemma 5.3](output/pdf/article.pdf#page=18) | [switch.tex:164](paper/switch.tex#L164) | A zero action with one small regressor coordinate implies the projection bound (5.11). |
| Construction 3.2 (p. 18) | [Construction 5.1](output/pdf/article.pdf#page=17) | [switch.tex:44](paper/switch.tex#L44) | The zero-input tests and separate row choices at the switch for 4/3 ≤ D ≤ 2. |
| Lemma 3.3 (p. 19) | [Lemma 5.4](output/pdf/article.pdf#page=19) | [switch.tex:209](paper/switch.tex#L209) | Both prediction radii during the initial zero-input interval and after restarts. |
| Lemma 3.4 (p. 20) | [Lemma 5.6](output/pdf/article.pdf#page=20) | [switch.tex:317](paper/switch.tex#L317) | Second and later successors at intermediate radii. Proved in E by (E.4) and domains 1–3 of (E.7). |
| Construction 3.5 (p. 20) | [Construction 5.2](output/pdf/article.pdf#page=17) | [switch.tex:61](paper/switch.tex#L61) | Tests at exit from the unit square for D ≥ 2. An immediate switch uses one observation in both rows. The delayed branch includes clipping and translated row squares. |
| Lemma 3.6 (p. 21) | [Lemma 5.5](output/pdf/article.pdf#page=20) | [switch.tex:282](paper/switch.tex#L282) | Scalar action estimate. Lemma C.1 gives the clipped endpoint and the rest of C handles the other gains. |
| Lemma 3.7 (p. 21) | [Lemma 5.7](output/pdf/article.pdf#page=21) | [switch.tex:329](paper/switch.tex#L329) | Second successor after the switch for D ≥ 2. All four domains and the zero-coordinate limit are in D. |
| Lemma 3.8 (p. 22) | [Lemma 5.8](output/pdf/article.pdf#page=21) | [switch.tex:347](paper/switch.tex#L347) | Small preceding state at an immediate switch. Domain 4 of (E.7) covers the extra transition. |
| Proposition 3.9 (p. 22) | [Proposition 5.9](output/pdf/article.pdf#page=22) | [switch.tex:416](paper/switch.tex#L416) | Stored prediction intervals (5.16) and convex hulls on blocks of at most four actions. The bound counts real variables. |

### Higher dimensions and the finite game

| Original | Current | TeX | Content and proof location |
|---|---|---|---|
| Theorem 4.1 (p. 24) | [Theorem 2.2](output/pdf/article.pdf#page=6) | [three-steps.tex:126](paper/three-steps.tex#L126) | Exact finite three-transition value, with parity dependence. The plane is in §2 and the other dimensions are in A. |
| Proposition 4.2 (p. 26) | [Proposition 8.5](output/pdf/article.pdf#page=35) | [leading.tex:301](paper/leading.tex#L301) | Four-transition lower bound in dimension three, including the stronger statement when the first control has norm at most two. |
| Construction 5.1 (p. 28) | [Construction 8.2](output/pdf/article.pdf#page=31) | [leading.tex:37](paper/leading.tex#L37) | Capped prediction before the determinant test and functional centering from the switch onwards. |
| Lemma 5.2 (p. 28) | [Lemma 8.3](output/pdf/article.pdf#page=32) | [leading.tex:70](paper/leading.tex#L70) | Dual witnesses with penalties for the capped coefficients. |
| Lemma 5.3 (p. 29) | [Lemma 8.4](output/pdf/article.pdf#page=32) | [leading.tex:104](paper/leading.tex#L104) | For sufficiently large D, windows with Rₙ₊₁ ≥ Dⁿ have local switch time n or n − 1. The two determinant estimates are separate. |
| Proposition 6.1 (p. 32) | [Proposition 6.3](output/pdf/article.pdf#page=25) | [minors.tex:178](paper/minors.tex#L178) | Frobenius projection and product bounds. The truncation uses the new Lemma 6.1. |
| Lemma 6.2 (p. 33) | [Lemma G.1](output/pdf/supplement.pdf#page=39) | [dimension.tex:17](paper/dimension.tex#L17) | Gaussian mass of a cube on a subspace. Includes the application of Prékopa’s Theorem 6. |
| Lemma 6.3 (p. 33) | [Lemma G.2](output/pdf/supplement.pdf#page=40) | [dimension.tex:56](paper/dimension.tex#L56) | Projected radius and the measure retained after fixing an image. |
| Proposition 6.4 (p. 34) | [Proposition 6.4](output/pdf/article.pdf#page=26) | [minors.tex:232](paper/minors.tex#L232) | Matrix completions for (6.9). Appendix G gives the known projected shift before each new image is chosen. |
| Lemma 6.5 (p. 35) | [Lemma 6.5](output/pdf/article.pdf#page=26) | [minors.tex:243](paper/minors.tex#L243) | Embedding by block averages with exact reconstruction of the larger feedback history. |
| Theorem 7.1 (p. 36) | [Theorem 7.1](output/pdf/article.pdf#page=28) | [horizon.tex:38](paper/horizon.tex#L38) | Finite-horizon continuity, the limiting intersection of safe actions, and stationary optimality in the information state. |
| Proposition 7.2 (p. 37) | [Proposition H.1](output/pdf/supplement.pdf#page=42) | [accuracy.tex:15](paper/accuracy.tex#L15) | Scaling and truncation of a finite history give the reciprocal error bound (7.3) for every T ≥ mⁿ. |
| Theorem 7.3 (p. 38) | [Theorem H.2](output/pdf/supplement.pdf#page=43) | [accuracy.tex:51](paper/accuracy.tex#L51) | Lattice bounds (H.1) for real parameters and finite rational computation for rational D and h. The matrix box remains real. |
| Theorem 8.1 (p. 39) | [Theorem 7.2](output/pdf/article.pdf#page=29) | [horizon.tex:130](paper/horizon.tex#L130) | Comparison of the values for sufficiently large D, equality under a sufficient first-action condition and unconditional algebraicity of the common limit. The alternating formula is (7.7). |
| Lemma 8.2 (p. 39) | [Lemma 7.3](output/pdf/article.pdf#page=29) | [horizon.tex:161](paper/horizon.tex#L161) | Centering starts at s with all observations of the segment retained. In every subsequent window (6.4) uses a regressor from before the switch. |

### Source appendices

| Original | Current | TeX | Content and proof location |
|---|---|---|---|
| Proposition A.1 (p. 41) | [Proposition 8.6](output/pdf/article.pdf#page=36) | [leading.tex:409](paper/leading.tex#L409) | The four-dimensional lower bound (8.10), proved in F including every possible first action. |
| Lemma A.2 (p. 41) | [Lemma F.1](output/pdf/supplement.pdf#page=33) | [four.tex:49](paper/four.tex#L49) | Preservation of half-differences for parallel sections near the center. |
| Lemma C.1 (p. 56) | [Lemma C.1](output/pdf/supplement.pdf#page=12) | [scalars.tex:26](paper/scalars.tex#L26) | The gain obtained from a clipped ratio. The six polynomial cases and the analytic cases remain in C. |

## Four statements made explicit

| Current | TeX | Origin and change of presentation |
|---|---|---|
| [Definition 1.1](output/pdf/article.pdf#page=2) | [introduction.tex:41](paper/introduction.tex#L41) | The two laws in source (1.4) are distinguished before the main theorem. |
| [Proposition 4.3](output/pdf/article.pdf#page=13) | [coefficient.tex:160](paper/coefficient.tex#L160) | Sufficiency of the allowed first actions in source §2.3 is now a proposition. |
| [Lemma 6.1](output/pdf/article.pdf#page=24) | [minors.tex:70](paper/minors.tex#L70) | The determinant expansions in source §§4 and 6 have a common telescoping proof, equation (6.2). It also gives (6.4), used in §7. |
| [Proposition 8.1](output/pdf/article.pdf#page=31) | [leading.tex:9](paper/leading.tex#L9) | The sharp asymptotic upper estimate in source (1.9) now has a separate statement (8.1) and proof in §8. |

## Reading across the rearrangement

* Source §2.1 and the first-action restrictions are together in §2. The strict first-action test and the lower bound are both consequences of (2.4). The planar sign and axis cases are in §2 and Proposition 4.3. The functional example now precedes its upper bound in §3. The coefficient example opens §4.
* The selection and restart rules from source §3 are together in §5.1. The source subsection on intermediate radii starts at Construction 5.1 in the new index, with its bounds now in Lemmas 5.4 and 5.6. Appendices B–E retain their letters and parameter ordering. Their program correspondence is in the [author audit](ACCEPTANCE.md).
* Source §4 supplies the minor construction and the polynomial bound in §6. Its fixed-time statements now sit next to the values they explain in §§2 and 8. Source §6 is represented by Theorem 6.2 and the ensuing estimates, including Appendix G. The new (1.9) collects the limiting statements. For the old (1.9), follow the index to (8.1).
* Source §§7 and 8 now form §7 and Appendix H. The comparison in (7.4) permits early switching, restarting or scaling. The hypothesis on the first action of an optimal finite policy suffices for equality. Source §5 and its determinant argument are in §8. Source Appendix A is now F. The current Appendix A proves the higher-dimensional part of the three-transition theorem.
* The [program reference table](README.md#program-references) gives the current pages for four comments inherited with the mathematical code.

The index tracks references and locations. The mathematical equivalences rely on the proofs. The rational tests of (2.4) and (6.2) are in [identities.py](reproducibility/identities.py). See [branch_checks.py](reproducibility/branch_checks.py) for the feedback, history, projection and subdivision examples, and [signed_example.py](reproducibility/signed_example.py) for the exact path in E.4.
