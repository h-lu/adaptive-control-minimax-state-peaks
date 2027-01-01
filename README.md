# Minimax state peaks in adaptive control

[![Lean CI](https://github.com/h-lu/adaptive-control-minimax-state-peaks/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/adaptive-control-minimax-state-peaks/actions/workflows/lean.yml)

**Haibo Lu · Shanghai Institute of Technology** · 27 December 2026

[Article (37 pp.)](reproduction/output/pdf/article.pdf) · [Supporting proofs (44 pp.)](reproduction/output/pdf/supplement.pdf) · [Complete manuscript](reproduction/output/pdf/complete.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25672473) · [Hexagon](https://hexagonmath.org/2612.08883v1)

## Research problem

What is the smallest worst-case state peak achievable by adaptive feedback when a fixed, unknown plant must be learned from its own observations?

Consider a fully actuated discrete-time linear system

$$
x_{t+1}=Ax_t+u_t+w_t,\qquad x_0=0,
$$

with $|A_{ij}|\leq\Delta$, $\lVert w_t\rVert_\infty\leq1$, and deterministic causal feedback $u_t=K_t(x_0,\ldots,x_t)$. Define the infinite-horizon minimax peak

$$
\gamma_n(\Delta)=\inf_K\sup_A\sup_{(w_t)}\sup_{t\geq0}\lVert x_t\rVert_\infty.
$$

This paper addresses the multidimensional minimax problem posed in [Ho's work on adaptive control, §9](https://arxiv.org/html/2608.13651v1#S9), distinguishing optimal long-run feedback from greedy one-step prediction centering.

## Main results

| Result | Conclusion |
| --- | --- |
| Exact planar minimax peak | $\gamma_2(\Delta)=V_3(\Delta)=1+2\Delta+2\Delta^2$ for every $\Delta\geq0$. |
| Greedy feedback is suboptimal | $\Gamma_2^{\mathrm{mid}}(\Delta)=1+2\Delta+3\Delta^2$; the exact gap is $\Delta^2$. |
| Sharp fixed-dimensional growth | $\gamma_n(\Delta)=\Theta_n(\Delta^n)$ as $\Delta\to\infty$. |
| Leading asymptotic constants | $c_2=2$, $c_3=8$, $16\leq c_4\leq24$, where $c_n=\lim_{\Delta\to\infty}\gamma_n(\Delta)/\Delta^n$. |
| Effective finite horizon | For sufficiently large $\Delta$, $V_N\leq\gamma_n\leq(1+K/\Delta)V_N$, with $N=n(n+1)+3$ and $K=4H_nH_{n+1}$. |

The planar lower bound applies to every deterministic causal controller. A constructive bounded-storage policy achieves it for all time; the paper also characterizes the optimal first actions. Here $H_k$ is the maximum absolute determinant of a $k\times k$ sign matrix.

## Lean formalization

**13 principal results have passed official verification** using Lean, Con-Ron and NanoDa. The complete formalization source is in [formalization/](formalization/).

| Formalized results | Lean declarations |
| --- | --- |
| Fixed-dimensional bounds, limits, order and joint growth | `fixedBounds`, `fixedLimits`, `fixedOrder`, `joint` |
| Finite-horizon comparison and effective limit | `horizonComparison`, `effectiveLimit` |
| One-correction theorem | `oneCorrection` |
| Planar lower bound and initial-state result | `planeAttack`, `start` |
| Exact planar value, optimal first actions, bounded storage and feedback branches | `plane`, `firstActions`, `storage`, `branches` |

All declarations are in the `StatePeaks.Target` namespace. The verification scope is these 13 principal results, not every auxiliary statement.

## Reproducibility and citation

- [Source and reproducibility ZIP](artifacts/minimax-final.zip) · [SHA-256](artifacts/minimax-final.zip.sha256)
- [Reproduction guide](reproduction/README.md) · [Lean verification guide](formalization/README.md)
- Haibo Lu, *Minimax state peaks in adaptive control* (2026). [DOI: 10.5281/zenodo.25672473](https://doi.org/10.5281/zenodo.25672473).

## AI disclosure

AI tools were used extensively to assist mathematical research, verification and manuscript preparation. The mathematical conclusions are based on the arguments presented in the paper. The author takes responsibility for the manuscript.

## License

Manuscript: [CC BY 4.0](PAPER-LICENSE.md). Original Lean code: [Apache-2.0](LICENSE). See [license scope](LICENSE-SCOPE.md) for third-party and reproduction materials.
