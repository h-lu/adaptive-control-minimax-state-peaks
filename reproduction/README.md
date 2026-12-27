# Minimax state peaks in adaptive control

Haibo Lu, Shanghai Institute of Technology · 27 December 2026 · Final author edition

**Read the [37-page article](output/pdf/article.pdf)** for the results, the feedback rules and the main proofs. The [44-page supporting proofs](output/pdf/supplement.pdf) give the longer arguments and the exact computations. Keep the two files together for links between them. For viewers that block links to nearby files, the [80-page joined edition](output/pdf/complete.pdf) contains the same mathematics with internal links. The joined edition has a single title and bibliography. All three PDFs use A4. The [expanded TeX](output/reading-copy.tex) compiles on its own to the joined PDF. The [paired checksums](output/READING.sha256) identify both files.

The [author audit](ACCEPTANCE.md) distinguishes the analytic proofs, exhaustive covers, conditional statement and examples. The [source concordance](CONCORDANCE.md) maps every result of the 73-page source, with a [machine-readable index](output/concordance.tsv) of equations and source locations. The [R2 comparison](output/r2-map.tsv) preserves all 230 numbers and volume assignments, including the 220 in the [R1 comparison](output/r1-map.tsv). The [earlier comparison](output/mainline-map.tsv) starts from the 212 labels of the 74-page edition. The [parallel verification note](notes/parallel.md) describes how the earlier computations were split and checked. The [source note](notes/bibliography.md) identifies the editions used for theorem and equation numbers.

## Results

The plant is a **single fixed** real matrix with entry bound $D=\Delta$. The system starts at zero, with additive disturbances of maximum norm at most one. At every step the controller observes the state history and takes an arbitrary deterministic action. The criterion is the supremum of the state maximum norm over all times. The infimum is over all causal controllers.

* In the plane, Theorem 1.2 gives $\gamma_2(D)=V_3(D)=1+2D+2D^2$ for every $D\ge0$. The table in §4 and the constructions in §§4–5 specify optimal actions. For each policy there is an admissible history attaining at least this peak by the third state. The feedback keeps the bound forever.
* Centering the feasible predictions in each row has exact planar cost $1+2D+3D^2$. Centering the separate coefficient intervals is optimal exactly up to the positive root $D_\star$ of $2D^3-D^2-D-1=0$. For $D_\star<D\le4/3$ an optimal controller modifies at most one control component at one history-dependent time per trajectory and uses the actions taken for further updates. Theorem 1.2 also classifies all optimal first actions.
* In each fixed dimension both the optimum and the functional midpoint have order $D^n$ as $D\to\infty$. For $n\ge2$ the leading coefficient of the optimum is real algebraic and is determined by a horizon of $n(n+1)+3$ transitions. It is at most $H_{n+1}/2$, with $H_k$ the largest absolute determinant of a sign matrix of order $k$. It equals 2 and 8 in dimensions two and three and lies in $[16,24]$ in dimension four. Theorem 6.2 gives joint bounds on the logarithm when $n$ also varies.
* For fixed $n\ge2$, $N=n(n+1)+3$, $K=4H_{n+1}H_n$ and sufficiently large $D$, Theorem 7.2 gives $V_N\le\gamma_n\le(1+K/D)V_N$. Equality of values can require changing an optimal finite policy before time $N$. The construction can switch early, restart or use scaling. Equality $\gamma_n=V_N$ follows if some optimal $N$-step policy starts with $\|u_0\|_\infty\le1$ or $\|u_0\|_\infty\ge1+K/D$. Existence and algebraicity of the common normalized limit require no such hypothesis.

## Program references

These locations supersede four comments in the preserved programs. The program bytes belong to the earlier computation.

| Program and line | Earlier pointer | Location in the joined text |
|---|---|---|
| [reflection.py, line 1](reproducibility/reflection.py#L1) | §2 | [§3, two reflections](output/pdf/complete.pdf#page=6) |
| [plane.py, line 181](reproducibility/plane.py#L181) | §3 | [§5.5, Proposition 5.9, bounded storage](output/pdf/complete.pdf#page=22) |
| [general.py, line 1](reproducibility/general.py#L1) | §§5–7 | [§6, general bounds](output/pdf/complete.pdf#page=23) and [§8, capped prediction](output/pdf/complete.pdf#page=31) |
| [boundaries.py, line 1](reproducibility/boundaries.py#L1) | (1.7) and Appendix A | [(1.7), first actions](output/pdf/complete.pdf#page=2) and [Appendix F, dimension four](output/pdf/complete.pdf#page=68) |

## Running the checks

Run from the directory containing this README. The archive contains all proof sources and evidence files. No network, external solver or original working tree is needed. Use unoptimized Python 3.10 or newer. The evidence checks and arithmetic use the Python standard library. The C++ stage needs g++ with C++20, POSIX threads and signed overflow sanitization. The zero-endpoint test also uses the undefined behavior sanitizer. The document build needs pdfLaTeX, latexmk, amsart, Latin Modern, mathtools, microtype, booktabs, hyperref and xr with PDF destination support. The `--links` check needs pypdf. The `package` command always includes it.

The recorded environment was CPython 3.14.4, g++ 15.2.0, pdfTeX 1.40.28 (TeX Live 2025/Debian), latexmk 4.87, xr 6.00 and pypdf 6.18.0. PDF bytes can depend on the TeX and font versions. The driver places temporary builds and executables under a local `tmp/`.

| Purpose | Command | Amount of work |
|---|---|---|
| Check the supplied evidence | `python3 -B reproduce.py check --links` | Files, actual PDF targets, integer statistics, manuscript counts and agreement with the serial transcript. Omit `--links` for a standard-library check. |
| Rebuild and check the reading copies | `python3 -B reproduce.py audit --links` | Fresh PDFs, page and link validation, label index, rational leaf counts, the nine histories, guard, signed path and local projection checks |
| Recreate the archive | `python3 -B reproduce.py package` | Same bounded scope, then deterministic packaging and ZIP validation |
| Recompute just the two parallel coverings | `python3 -B reproduce.py covers -j 5` | All 44 signed roots, including the full 3.51 billion leaves |
| Replay the original finite computations | `python3 -B reproduce.py replay --links -j 5` | Audit, all proof computations, fixed-plant examples and finite games, including the 618,177-state grid certificate |

### Reading the finite checks

**Rational cells in Appendix B.** The [leaf counts](output/leaf_counts.txt) group all recorded reasons from [boxes.py](reproducibility/boxes.py) and check the 12 entries on [page 47](output/pdf/complete.pdf#page=47). The four columns partition each rational tree by its first successful test. A cell can have feasible states even when the domain of a strict violation is empty. The correction column counts cells on which the correction suffices if triggered. These counts give no distribution of trajectories.

**Projection examples.** Equations (E.13)–(E.17) bound a particular half-difference from the selected rows. The relaxed support takes the maximum over the outer set. The second bound needs the actual rows. The [single index](output/histories.txt) supplies the data for the [nine examples](output/pdf/complete.pdf#page=63). [histories.py](reproducibility/histories.py) reconstructs the two fixed matrices, disturbances, states and actions in each case and checks all 63 table cells. The first rows are $D(p-d)$ and $D(p+d)$ in that order. The actual, relaxed and observation bounds are ordered by $1,2,*$ on $V$ and then $X$. The data include two storage modes, a later transition and a switch where the two rows retain different observations. For `endpoint` use `plane.Controller(2, "intermediate", bounded=True)` for Construction 5.1. With $x_1=(1,1)$ and $x_2=(3,-2)$ this gives $u_2=(-1,1/2)$. The default `plane.Controller(2, bounded=True)` uses Construction 5.2 and gives $u_2=0$.

**Local tests.** The [projection test](reproducibility/projections.py) compares the first eight histories with the integer code on eight nodes. The [earlier formula tests](reproducibility/revision_checks.py) include the ninth history, interval endpoints, determinants and the cubic contact. See the [projection record](output/projections.txt), the [retained formula record](output/revision_checks.txt) and the [scope of the evidence](ACCEPTANCE.md). The [guard test](reproducibility/guard.py) compares both C++ sources on the empty domain and nearby intervals. The [record](output/guard.txt) distinguishes direct node calls from full traversals.

**Exhaustive evidence.** The [historical input manifest](reference/r2-coverage-inputs.sha256) identifies the exact 23 inputs used for the 44 signed roots and 3,512,908,988 leaves. For its `reproducibility/terminal.cpp` entry read [the archived source](reference/r2-terminal.cpp). The other 22 paths are unchanged. The [current input manifest](output/coverage-inputs.sha256) instead uses [the guarded source](reproducibility/terminal.cpp#L162). The guard closes the empty case $\max(z_+,h_+)=0$ in domain 3 before dividing. The [coverage note](notes/parallel.md) explains why all completed traversals are unaffected. Both JSON reports, timings and transcripts are the original records. No fresh full traversal is claimed for the guarded file. The modes `check`, `build`, `audit` and `package` avoid the long traversals.

**Depth.** Each signed root starts at zero. The JSON field `depth` is that tree's largest leaf depth, even across worker handoffs. The field `cumulative_depth` is the running maximum through that root in the same region or domain. The mixed text lists each root's own depth. The terminal text lists the running maximum as `depth so far`. For domain 3, $(+,+,-)$ has depth 49 and cumulative depth 63.

### Optional full execution

The `covers` and `replay` commands are alternatives for an optional fresh run. A full replay already includes both parallel coverings. It compares the entire verification transcript with [the source replay](reference/serial.txt) and the two full sets of signed statistics with [mixed.json](output/mixed.json) and [terminal.json](output/terminal.json). A mismatch, unresolved cell, failed worker, overflow trap or failed subprocess exits unsuccessfully. Jobs can range from 1 to 6. The two phases run successively. In the earlier parallel run the two phases together took 693.64 seconds using five workers. This timing excludes the rest of the suite.

For a full mathematical replay without TeX, run `python3 -B reproducibility/verify.py --large-grid -j 5`. This prints the verification log. The individual entry points for the two long calculations are `python3 -B reproducibility/parallel.py mixed -j 5` and `python3 -B reproducibility/parallel.py terminal -j 5`. Each compares its output with the pinned serial segment. To save the detailed counts, pass `--details` followed by a directory in which the output files do not yet exist.

The optional `--frozen PATH` compares the original 50 files, ZIP, manifest, source locations and the arithmetic shared by the two implementations, with read-only access to the indicated source tree. With `--mainline PATH` the driver also reads the prior 76-file edition, its expanded source and, when present, its ZIP and external digest. The option `--r1 PATH` compares the 86-file R1 manifest, the contents, the expanded source and the archive and digest when present. The analogous `--r2 PATH` checks all 94 R2 files and the expanded source, plus the archive and sidecar if present. These comparisons are optional after extraction. The bounded audit does not launch either long traversal.

## A fixed-plant example

The following example exhibits the loss of coefficient centering at $D=5/4$. The disturbance sequence and plant are identical in both runs. The corrected controller sees only the states.

```sh
PYTHONPATH=reproducibility python3 -B - <<'PY'
from fractions import Fraction as Q
from plane import coefficient_witness, simulate, norm

d = Q(5, 4)
old, plant, noise = coefficient_witness(d, d)
new, modes = simulate(d, "optimal", plant, noise, bounded=True)
assert modes[2] == "one correction"
assert norm(old[4]) == Q(853, 128)
assert norm(new[4]) == Q(813, 128)
assert norm(new[4]) <= 1+2*d+2*d*d < norm(old[4])
print(norm(old[4]), norm(new[4]), modes)
PY
```

For online feedback, create `plane.Controller(d, bounded=True)` once per trajectory. Call `act(state)` on the successive observed vectors, starting with zero. Use integers or fractions for the data. An optional `initial=(b,0)` may specify an admissible first action from (1.7), with either axis available. At $4/3$ and 2 the default selects Constructions 4.4 and 5.2, respectively.

## Source and preservation

* [complete.tex](paper/complete.tex), [article.tex](paper/article.tex) and [supplement.tex](paper/supplement.tex) read the same [article body](paper/article-body.tex) and [supporting proofs](paper/supporting-proofs.tex) as applicable. Compile in this order in one fresh directory. The joined file provides the label data for calls from the article to the supporting proofs. The supplement imports article labels.
* In an editable copy, `python3 -B reproduce.py build --links` writes the PDFs, expanded source, paired digests, label indices and PDF report. The build fixes the timestamp and rejects TeX warnings and box diagnostics. The program `python3 -B reproduce.py package` compares a fresh build and the short test outputs, checks the evidence and generates [SHA256SUMS](SHA256SUMS), `output/minimax-final.zip` and its external `.sha256` file. It does not recalculate the long covers. The package step checks that the human-readable concordance still has the correct source and page links.
* Verify a supplied ZIP and digest together from their directory with `sha256sum -c minimax-final.zip.sha256`. Inside the extracted directory run `sha256sum -c SHA256SUMS` or the check command above. The ZIP contains its manifest. Neither the ZIP nor its external digest is included recursively.
* The manifests [serial.sha256](reference/serial.sha256), [mainline.sha256](reference/mainline.sha256), [r1.sha256](reference/r1.sha256) and [r2.sha256](reference/r2.sha256) are historical and refer to their own source trees. Use [SHA256SUMS](SHA256SUMS) to check this edition. The files [reference/literature.md](reference/literature.md) and [reference/baseline-audit.md](reference/baseline-audit.md) are unmodified historical context. The paper supplies its own proofs and does not presuppose the private project notes mentioned there.
* The manuscript discloses extensive use of OpenAI Codex (GPT-6.3 Astra) in mathematical development, literature work, writing and computation. This package records author-side verification. The arguments and calculations have not been formally verified. This record makes no claim of independent certification or priority.
