# Minimax state peaks in adaptive control

**Haibo Lu, Shanghai Institute of Technology** · 27 December 2026

## The paper

| Artifact | Description |
| --- | --- |
| [Article (PDF)](reproduction/output/pdf/article.pdf) | 37 pages: main results, optimal feedback rules, and principal proofs. |
| [Supporting proofs (PDF)](reproduction/output/pdf/supplement.pdf) | 44 pages: longer proof details and exact rational/integer computations. Keep these two PDFs together for companion links. |
| [Complete paper (PDF)](reproduction/output/pdf/complete.pdf) | 80 pages: unified manuscript with internal links and all proofs. |
| [Standalone expanded LaTeX](reproduction/output/reading-copy.tex) | Source of the complete paper. |
| [Source and reproducibility bundle (ZIP)](artifacts/minimax-final.zip) | Frozen scientific package, including all three PDFs, LaTeX sources, reproducibility programs and output evidence. [SHA-256](artifacts/minimax-final.zip.sha256). |

## Research question and significance

In adaptive control, one can often minimize the worst *next* state by choosing the midpoint of its predicted interval. That decision need not minimize the worst state over the entire future. The fundamental question is whether a controller that is willing to allow a larger one-step prediction error, in exchange for better information or a more favorable subsequent state, can provably achieve a smaller all-time peak.

We study the model

```text
x_0 = 0
x_(t+1) = A x_t + u_t + w_t
|A_ij| <= Delta,  ||w_t||_infty <= 1,
```

where a single fixed real matrix A is unknown, the full state history is observed, and the controller takes arbitrary deterministic causal actions without a magnitude bound. The objective is the infimum, over all such feedback laws, of the supremum of the state infinity norm over admissible fixed matrices, disturbances and times. This is a worst-case peak criterion, not a cumulative-regret or a quadratic-cost objective.

The [source question in Ho, arXiv:2608.13651, §9](https://arxiv.org/html/2608.13651v1#S9) reports the exact multivariate minimax peak as an open frontier after a scalar midpoint theorem and raises fixed-dimension growth-order questions. This paper determines the planar value and establishes the growth-order results in the specific model above. It also gives a precise distinction between greedy prediction centering, coefficient centering and unrestricted causal feedback. The resulting separation is especially informative for adaptive control because the proof compares controllers against the same fixed-plant uncertainty class, not against an adversary permitted to change the matrix over time.

## Main results

* **Exact planar value for every uncertainty radius.** Theorem 1.2 proves that the all-time minimax value equals the three-step minimax value:

  ```text
  gamma_2(Delta) = V_3(Delta) = 1 + 2 Delta + 2 Delta^2
  ```

  for every Delta >= 0. The lower bound applies to all deterministic causal controllers in the stated model; an explicit optimal feedback law holds the bound for all later times. The paper also classifies optimal first actions.

* **Greedy prediction centering is suboptimal in dimension two.** Its exact worst-case peak is

  ```text
  1 + 2 Delta + 3 Delta^2.
  ```

  The excess over the optimum is exactly Delta^2. Coefficient midpoint feedback is optimal precisely up to the positive root of 2 Delta^3 - Delta^2 - Delta - 1 = 0 (approximately 1.233752). For Delta above this root and at most 4/3, an optimal controller needs at most one correction of one control component at one history-dependent time on each trajectory. For every Delta, an optimal all-time controller with at most ten half-planes per row and bounded additional scalar storage is constructed.

* **All fixed dimensions.** Both the optimum and functional midpoint have order Delta^n as Delta tends to infinity. The optimum's leading coefficient in each fixed dimension n >= 2 is real algebraic, determined by a finite horizon of n(n+1)+3 transitions, and at most H_(n+1)/2, where H_k is the largest absolute determinant of a sign matrix of order k. The coefficient equals 2 and 8 in dimensions two and three; in dimension four it lies in [16,24]. These are leading asymptotic coefficients, not claims of a complete exact formula in every dimension.

* **Finite-to-infinite horizon comparison.** For fixed n >= 2, N=n(n+1)+3, K=4 H_(n+1) H_n, and sufficiently large Delta, Theorem 7.2 gives

  ```text
  V_N <= gamma_n <= (1 + K/Delta) V_N.
  ```

  Under a stated sufficient condition on the first action of an optimal finite-horizon policy, the two values are exactly equal. Existence and algebraicity of the common normalized leading limit do not require this additional condition. See the theorem for the explicit hypotheses.

## Proof and reproducibility

The article combines analytical bounds, constructive deterministic control laws, finite-horizon arguments, and computer-assisted exhaustive rational and integer checks in the planar upper-bound proof. The supplied evidence contains detailed results for 44 signed roots and 3,512,908,988 leaves across the two large coverings. The package distinguishes these exhaustive domain-covering arguments from illustrative finite trajectories.

The frozen [scientific package](reproduction/) is kept intact, including its [original detailed README](reproduction/README.md), [proof and evidence audit](reproduction/ACCEPTANCE.md), [source concordance](reproduction/CONCORDANCE.md), [file manifest](reproduction/SHA256SUMS) and [verification driver](reproduction/reproduce.py). The separate ZIP contains the same files. To check the supplied evidence, rebuild the PDFs and run the bounded verification:

```bash
cd reproduction
sha256sum -c SHA256SUMS
python3 -B reproduce.py check --links
python3 -B reproduce.py audit --links
```

This requires Python 3.10+, pypdf for PDF links, g++ with C++20, and pdfLaTeX/latexmk for the document rebuild. The long calculations are explicitly separate: `python3 -B reproduce.py covers -j 5` executes the full parallel coverings; `python3 -B reproduce.py replay --links -j 5` additionally runs the original finite calculations. See the detailed README for expected scope, dependencies, and output comparisons.

The exact proofs and computations establish the stated mathematical results through analytic arguments and exhaustive computations; they have not been formally verified in Lean or another proof assistant. The paper does not assert an exact peak formula in general n, an exact value of the four-dimensional leading coefficient, an extension to time-varying matrices, bounded control inputs or stochastic risk criteria, or an automatic applicability of certificate examples outside their proven domains.

## Citation

Haibo Lu, *Minimax state peaks in adaptive control*, manuscript, 27 December 2026.

The author and institution are given on the paper. For precise reproduction, cite the repository revision and the frozen scientific ZIP SHA-256:

```text
2b87ebd096d7ae58e572696575a1550f313f19eb5d794d40e3b1649329267815
```

## Use of AI

OpenAI Codex (GPT-6.3 Astra) was used extensively to assist in developing and checking mathematical arguments, searching the literature, preparing and revising the manuscript, and preparing and running reproducible computational materials. The mathematical conclusions are based on the arguments presented in the paper. The author takes responsibility for the manuscript.

## License

The manuscript and its manuscript LaTeX source are provided under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). See [LICENSE.md](LICENSE.md) for scope. Scientific records and accompanying reproducibility files are preserved as supplied; no additional software license is assigned by this manuscript license notice.
