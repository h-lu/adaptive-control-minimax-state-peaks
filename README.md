# Minimax state peaks in adaptive control

[![Original seven-target verification run](https://github.com/h-lu/adaptive-control-minimax-state-peaks/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/adaptive-control-minimax-state-peaks/actions/workflows/lean.yml)
[![Correction-only official verifier](https://github.com/h-lu/adaptive-control-minimax-state-peaks/actions/workflows/lean-correction.yml/badge.svg?branch=main)](https://github.com/h-lu/adaptive-control-minimax-state-peaks/actions/workflows/lean-correction.yml)
[![Plane initial targets official verifier](https://github.com/h-lu/adaptive-control-minimax-state-peaks/actions/workflows/lean-plane-initial.yml/badge.svg?branch=main)](https://github.com/h-lu/adaptive-control-minimax-state-peaks/actions/workflows/lean-plane-initial.yml)
[![Four heavy targets official verifier](https://github.com/h-lu/adaptive-control-minimax-state-peaks/actions/workflows/lean-plane-initial.yml/badge.svg?branch=ho-four-heavy-stack-ci-20270101)](https://github.com/h-lu/adaptive-control-minimax-state-peaks/actions/runs/53153348584)

**Formalization scope:** All 13 principal targets have passed official verification across their exact source commits. The four resource-intensive targets passed on the [verified proof commit](https://github.com/h-lu/adaptive-control-minimax-state-peaks/tree/295f99d0a86135dc1c7f4597e3721b65663c9dee), with the proof files retained on a separate branch. The badges track separate workflows, not the entire paper. See the detailed principal-target table below.

**Haibo Lu · Shanghai Institute of Technology**  
27 December 2026

[**Read the article (37 pp.)**](reproduction/output/pdf/article.pdf) · [Supporting proofs (44 pp.)](reproduction/output/pdf/supplement.pdf) · [Complete manuscript](reproduction/output/pdf/complete.pdf) · [Source and reproducibility package](artifacts/minimax-final.zip)

## Research problem

How small can feedback keep the state of an uncertain dynamical system, uniformly over all time, when the controller must learn the plant from its own observations?

Consider the fully actuated discrete-time linear system

$$
x_{t+1}=Ax_t+u_t+w_t,\qquad x_0=0,
$$

$$
|A_{ij}|\leq\Delta,\qquad \lVert w_t\rVert_\infty\leq1.
$$

Here $A\in\mathbb R^{n\times n}$ is a fixed but unknown matrix. The controller observes the complete state history and chooses $u_t=K_t(x_0,\ldots,x_t)$ deterministically, with no bound on control amplitude. The minimax peak is

$$
\gamma_n(\Delta)=\inf_K\quad \sup_A\quad \sup_{(w_t)}\quad \sup_{t\geq0}\lVert x_t\rVert_\infty.
$$

The question originates in [Ho's work on adaptive control, §9](https://arxiv.org/html/2608.13651v1#S9). In the scalar model, the optimal strategy centers the one-step prediction interval. The multidimensional problem asks for the minimax peak and its growth as uncertainty increases.

This problem matters because minimizing the next prediction error and minimizing the worst state over the whole trajectory are fundamentally different objectives. A feedback action can affect both the immediate state and the information available for future decisions. The paper determines when exploiting that distinction yields a genuine improvement.

## Main theorems

### 1. Exact minimax peak in dimension two

**Theorem 1.2.** For every uncertainty radius $\Delta\geq0$,

$$
\boxed{\gamma_2(\Delta)=V_3(\Delta)=1+2\Delta+2\Delta^2,}
$$

where $V_3$ is the minimax value through the third transition.

A three-transition lower bound applies to every deterministic causal controller. A constructive feedback law achieves the same bound for all subsequent times, using bounded storage. This resolves the planar minimax question, including optimal first actions.

### 2. Exact cost of greedy prediction centering

The feedback rule that centers the next prediction interval has worst-case peak

$$
\Gamma_2^{\mathrm{mid}}(\Delta)=1+2\Delta+3\Delta^2.
$$

Consequently,

$$
\Gamma_2^{\mathrm{mid}}(\Delta)-\gamma_2(\Delta)=\Delta^2.
$$

Thus even in dimension two, the greedy strategy is strictly suboptimal whenever $\Delta>0$. The paper characterizes the optimal first actions and the precise range in which coefficient-midpoint feedback is optimal. Its threshold is the positive root of

$$
2\Delta^3-\Delta^2-\Delta-1=0.
$$

### 3. Sharp growth order in every fixed dimension

The minimax peak and functional-midpoint policy both have order $\Delta^n$ as $\Delta\to\infty$ for each fixed $n$. In particular,

$$
\gamma_n(\Delta)=\Theta_n(\Delta^n).
$$

For $n\geq2$, the normalized minimax peak has a real algebraic limit

$$
c_n=\lim_{\Delta\to\infty}\frac{\gamma_n(\Delta)}{\Delta^n},
\qquad
c_n\leq\frac{H_{n+1}}2,
$$

where $H_k$ is the largest absolute determinant of a $k\times k$ sign matrix. The paper determines two leading constants exactly and gives a certified interval for the next:

$$
c_2=2,\qquad c_3=8,\qquad 16\leq c_4\leq24.
$$

### 4. A finite horizon determines the leading coefficient

Let $N=n(n+1)+3$ and $K=4H_{n+1}H_n$. Theorem 7.2 establishes, for each fixed $n\geq2$ and sufficiently large $\Delta$,

$$
V_N(\Delta)\leq\gamma_n(\Delta)
\leq\left(1+\frac{K}{\Delta}\right)V_N(\Delta).
$$

This connects the infinite-time adaptive-control problem to an explicitly bounded finite-horizon problem. Under the additional sufficient condition on the first action stated in the theorem, the two values coincide exactly.

## Lean formalization




The isolated [Plane initial entry](formalization/PeakReview/PlaneInitial/Solution.lean) verifies `planeAttack` and `start` with a smaller dependency closure, using the unchanged original proof lemmas. Its [comparison module](formalization/PeakReview/PlanarChallenge.lean) preserves the exact statement types and aligns an identical numeral-instance proof name. Both targets have passed local exact comparison, the three-standard-axiom audit and three local kernel replays. The dedicated workflow tracks official verification; the other four resource-intensive targets are not included in this run.

The [frozen Lean source](formalization/) uses Lean 4.36.0 and a pinned Mathlib revision. The original paper and supporting proofs are unchanged. [Statement.lean](formalization/Statement.lean) gives precise propositions; [Challenge](formalization/PeakReview/Challenge.lean) and existing Solution modules specify corresponding declarations. Certificates are Lean source; compiled objects and exported proof caches are excluded.

**Verification scope (30 December 2026).** All 145 frozen target declarations compiled in Lean and passed the recorded axiom audit. Thirteen principal target declarations passed independent **local** Con-Ron verification, including nine checked in a single run completed after 20 h 34 min. The remaining 132 targets have no full independent-verification verdict. The [local verification receipt](formalization/evidence/PRINCIPAL13-VERDICT.json), [axiom audit](formalization/evidence/all145-axioms.log), and [frozen source manifest](formalization/evidence/FROZEN-SOURCE.sha256) distinguish these scopes. The original 6,486-file source inventory and its receipts remain available at the [prior public commit](https://github.com/h-lu/adaptive-control-minimax-state-peaks/tree/11c14c47aa0ea45f2cb5d12654d0695e3e5d1353). Only the single Correction Solution entry is changed by the current resource repair; all other original files and mathematical statements remain unchanged. A separate [Correction comparison module](formalization/PeakReview/CorrectionChallenge.lean) preserves its exact theorem type and mathematical definitions while aligning the name of an identical generated auxiliary proof used in `oriented`. The unmodified Lake comparator passed locally on the resulting dependency graph. The [resource-repair receipt](formalization/evidence/CORRECTION-RESOURCE-LOCAL-VERDICT.json) records a separate, locally exact proof of the same Correction target, using a smaller certificate and 54 new isolated Lean modules. The existing Challenge, comparator configuration, and mathematical definitions are unchanged. The independent local cold build, exact exported Lake comparison, and recorded three kernel replays succeeded in 38.5 minutes. The locally installed Con-Ron differs from the pinned hosted version; the dedicated hosted Correction run subsequently passed. All other 61 group dependency closures are unchanged. The [candidate notes](formalization/README.md) retain historical build documentation; the dated receipt supersedes their earlier outstanding-status statements.

| Principal declaration group | Local independent verification | GitHub official verifier |
| --- | --- | --- |
| Fixed: `fixedBounds`, `fixedLimits`, `fixedOrder` | Passed | [Passed (3)](https://github.com/h-lu/adaptive-control-minimax-state-peaks/actions/runs/52728695742) |
| Joint: `joint` | Passed | [Passed (1)](https://github.com/h-lu/adaptive-control-minimax-state-peaks/actions/runs/52728695742) |
| Horizon: `horizonComparison`, `effectiveLimit` | Passed | [Passed (2)](https://github.com/h-lu/adaptive-control-minimax-state-peaks/actions/runs/52728695742) |
| Correction: `oneCorrection` | [Resource-repaired proof (local)](formalization/evidence/CORRECTION-RESOURCE-LOCAL-VERDICT.json) | [Passed (1)](https://github.com/h-lu/adaptive-control-minimax-state-peaks/actions/runs/52869968464) |
| Plane initial: `planeAttack`, `start` | Passed | [Passed (2)](https://github.com/h-lu/adaptive-control-minimax-state-peaks/actions/runs/52945922062) |
| Plane: `plane`, `firstActions` | Passed | [Passed (2)](https://github.com/h-lu/adaptive-control-minimax-state-peaks/actions/runs/53153348584) |
| Storage: `storage`, `branches` | Passed | [Passed (2)](https://github.com/h-lu/adaptive-control-minimax-state-peaks/actions/runs/53153348584) |

The GitHub workflow calls the pinned Palomar reusable **full** verification workflow for seven selected principal targets. The six successful targets in the original run are unchanged. The six successful official results refer to their historical source commit. The original seven-target workflow remains available for manual dispatch; the separate Correction-only workflow runs the same pinned full verifier on the revised proof, without rerunning the six unchanged targets. The badges report their respective workflows, not Palomar registry admission. The isolated Plane initial workflow covers two additional official targets. The four resource-intensive targets share a large proof dependency graph and are not part of that run. They passed the pinned full comparator in a [separate official run](https://github.com/h-lu/adaptive-control-minimax-state-peaks/actions/runs/53153348584) using [exact proof source 295f99d](https://github.com/h-lu/adaptive-control-minimax-state-peaks/tree/295f99d0a86135dc1c7f4597e3721b65663c9dee/formalization); Lean, Con-Ron and NanoDa all accepted with no errors or warnings. Their source is on the verified branch rather than main. This completes official verification of the 13 selected principal targets across the recorded versions, not of all 145 frozen declarations. Neither local verification nor CI substitutes for external peer review.

Check the current source inventory (the earlier frozen manifest is historical and retained unchanged):

```sh
cd formalization
sha256sum -c evidence/CORRECTION-RESOURCE-SOURCE.sha256 --quiet
```

The original Lean code is Apache-2.0; manuscript licensing remains CC BY 4.0. See [license scope](LICENSE-SCOPE.md).

## Proof method and reproducibility

The results combine analytic lower bounds, constructive feedback laws, finite-horizon comparison, and exact computer-assisted coverings of continuous uncertainty domains. The planar proof is accompanied by rational and integer certificates: the two large coverings contain 44 signed roots and 3,512,908,988 leaves.

The [frozen scientific package](artifacts/minimax-final.zip) contains the manuscript, supporting proofs, source, verification programs, and exact output evidence. The [reproduction directory](reproduction/) preserves that package unchanged, including its [detailed guide](reproduction/README.md), [proof and evidence audit](reproduction/ACCEPTANCE.md), [concordance](reproduction/CONCORDANCE.md), and [SHA-256 manifest](reproduction/SHA256SUMS).

Check the supplied evidence and rebuild the manuscript with:

~~~bash
cd reproduction
sha256sum -c SHA256SUMS
python3 -B reproduce.py check --links
python3 -B reproduce.py audit --links
~~~

For the full parallel covering computation, use `python3 -B reproduce.py covers -j 5`. The full replay is `python3 -B reproduce.py replay --links -j 5`. See the reproduction guide for the toolchain and the distinction between bounded checks and the full calculation.

## Citation and files

Haibo Lu. *Minimax state peaks in adaptive control*. 27 December 2026.

[**Zenodo (DOI: 10.5281/zenodo.25672473)**](https://doi.org/10.5281/zenodo.25672473) · [**Hexagon (2612.08883v1)**](https://hexagonmath.org/2612.08883v1)

- [Article PDF](reproduction/output/pdf/article.pdf)
- [Supporting proofs PDF](reproduction/output/pdf/supplement.pdf)
- [Complete manuscript PDF](reproduction/output/pdf/complete.pdf)
- [Standalone expanded LaTeX](reproduction/output/reading-copy.tex)
- [Source and reproducibility ZIP](artifacts/minimax-final.zip) · [Checksum](artifacts/minimax-final.zip.sha256)

## Use of AI

OpenAI Codex (GPT-6.3 Astra) was used extensively to assist in developing and checking mathematical arguments, searching the literature, preparing and revising the manuscript, and preparing and running reproducible computational materials. The mathematical conclusions are based on the arguments presented in the paper. The author takes responsibility for the manuscript.

## License

The manuscript and its LaTeX source are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). See [LICENSE.md](PAPER-LICENSE.md) for the scope of the license; scientific records and accompanying reproduction files are preserved as supplied.
