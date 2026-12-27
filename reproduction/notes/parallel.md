# Exact successor coverings

This note records the complete runs in the earlier 74-page edition, identified by [its manifest](../reference/mainline.sha256). For that edition both traversals in Appendix E were replayed in a new directory with the inputs listed in [the historical input list](../reference/r2-coverage-inputs.sha256). The jobs used five workers, one phase at a time, on 26 December 2026 UTC (27 December in Japan). The other full certificate calculations are the frozen serial evidence in [serial.txt](../reference/serial.txt). They are available for fresh execution from the package. The archived timings below belong to that earlier computation. The R1 and R2 authors retained these programs, all 23 inputs and the detailed reports without repeating the two full traversals during either revision. A separate complete execution of the R1 package subsequently provided the same signed statistics, including depths and job counts. A subsequent segmented full run of the R2 programs reproduced both per-root reports and the combined transcript. These executions all used the archived predicate.

## Arithmetic and coverage

Each signed root is identified by its domain and ordered signs. The second-successor problem has 3 domains with 4 sign choices each. The later problem has 4 domains with 8 sign choices each. Within a root, a node is identified conceptually by its path of lower and upper choices from that root. The path is represented in memory by the resulting box and its absolute depth. A split is performed **after** contraction on the first coordinate of greatest weighted width. The midpoint rounds down. The two children are tested as closed boxes. For disjoint assignment of a point one may give the common midpoint to the lower child and zero signs to the positive branch. Checking the shared faces on both sides preserves the original certification. Some sufficient conditions have overlapping geometric domains. Their proof obligations have distinct root identifiers.

The archived parallel predicate and the serial source are byte-identical in the following arithmetic ranges. For this comparison the C++ input is [r2-terminal.cpp](../reference/r2-terminal.cpp). The hashes refer to the beginning marker up to but excluding the end marker, with LF endings. The last two columns locate the same ranges in the two versions.

| File | Start | End in serial source | End in archived parallel source |
|---|---|---|---|
| mixed.py | from support | def prove | BUDGET = |
| terminal.cpp | using Int = | void info | // A job owns |
| terminal.cpp | // Expose individual | int main | int main |

The corresponding SHA-256 values in order are

```
8c1c203925eaa31cefdd495cb3b424fcc5544fa5aab572b0b5988bc1c49c2315
c94509db86ea78696ae2cde94008b283826a863d7d21fbda73563755e32bab21
d6a102265dff68351dc557fc2d2498412ee6464ac71489020ee276f96e066d56
```

Python uses arbitrary-precision integers. C++ uses signed 64-bit integers for interval arithmetic and statistics, with nonrecovering signed overflow checks. The production program prints only integer data. Both retain the original endpoint and depth failures at 120 and 144, respectively. The limit applies to a node still requiring subdivision. An accepted leaf at the limit is valid.

A worker receives one previously untested node. It evaluates at most $2^{15}$ nodes in Python or $2^{19}$ in C++, following the serial order inside this subtree. On exhaustion the untested stack is returned intact. C++ implements the same operation recursively by returning each untouched child at the frontier. For $s$ splits, $l$ closed leaves and $r$ returned nodes, the local check is
$l+r=s+1$. Indeed a split replaces one pending node by its two children and a leaf removes one. The two child paths differ at their first new bit. Thus the active subtrees and the returned subtrees always partition the remaining paths, by induction from the signed roots. Requeuing removes no ancestor tests and repeats none. At exhaustion the global check for each root is $l=s+1$. These counts are safeguards in addition to the partition argument.

Python submits at most twice the worker count in unresolved futures, consumes each result once and propagates exceptions, including a broken pool. A C++ worker owns its job after removal from the queue. Each pop and each result commit uses a common mutex. The outstanding count is the number of queued plus owned jobs. It changes by $r-1$ on commit. Workers stop normally only at zero. The first exception wakes all waiters and causes a failing exit after joining. A trapped overflow aborts the executable and fails the calling subprocess. Missing roots, malformed counts, depth discrepancies and unsuccessful exits invalidate the run.

For a fixed job budget the descendant jobs of each node depend only on its box and absolute depth. By induction the set of jobs is independent of worker count and completion order. Counts add, depths combine by maximum, and the final report follows the serial domain and sign order. C++ reports the maximum at each sign separately. The original serial C++ report gives only the running maximum through that sign. The byte comparison uses that same running maximum. The additional individual depths are retained in JSON.

A JSON record's `depth` is the largest leaf depth in that signed tree, starting at zero. The `cumulative_depth` field is the maximum of the depths through that sign in the current region or domain, reset at the start of the next group. For the continuation roots $(+,+,+)$ and $(+,+,-)$ the individual depths are 63 and 49. The text `depth so far` reports 63 both times. For the mixed stage the text reports individual depths.

## The zero upper endpoint in domain 3

The [input list for the archived runs](../reference/r2-coverage-inputs.sha256) has digest `366df1e0890db660b205130c13649422003fb4b4e1b536400c136603092b8862`. The [active list](../output/coverage-inputs.sha256) has digest `6a1be80fbfb90c508de3d768e1620e72240b1b522bb5718d0d4716bd0c1b4c77`. The 21 Python modules reached from `verify.py` and the serial comparison record are identical across the lists. The [source test](../reproducibility/guard.py) requires literal insertion of one line at one location in the archived C++ file.

| Role | C++ SHA-256 |
|---|---|
| [Source of archived results](../reference/r2-terminal.cpp) | `059b0f0e5d37ad9bb0f1af6a02c0dc97809a7aad5ab409ff28c589850f1e3cb7` |
| [Current source](../reproducibility/terminal.cpp#L162) | `70a23b77778f8b850d92d547dffa7871032458ac20ea61b13160fff598e1526b` |

For `Cont` the coordinates are nonnegative magnitudes. In domain 3 the constraint is $M=\|Z\|_\infty\ge 1/q$ with $1/2\le q\le 3/4$. If both upper endpoints vanish, $M=0$ and no point is admissible. The guard returns true for this empty cell before computing the reciprocal. It leaves every positive maximum, including one zero coordinate, to the existing arithmetic. Other families omit this branch at compile time.

In the archived program the only operation before the reciprocal in this branch was to update the lower bound on $q$ if the larger lower endpoint was positive. There was no early return. A zero maximum would call `down(S*S,0)` and hence `up(-S*S,0)`, which throws. The worker would propagate the exception and the driver would fail. Thus no such call occurred in a completed computation. At every visited node the guarded program therefore gives exactly the same decision and contracted intervals. From identical roots, induction on depth gives identical child boxes because the weights, tie rule, rounding, budget and inherited depth are unchanged. The archived results apply to the same nonempty domains. This argument uses successful execution and the exact source comparison. Counts alone would not imply the claim.

The [bounded comparison](../output/guard.txt) exercises all eight signs at each endpoint of $q$ and on the full interval. It checks direct returns, three absolute depths per empty cell, ordinary invalid-divisor failure, and the contracted fields for a range of positive maxima. These are local regression checks. The complete historical traversal supplies the exhaustive evidence.

## Retained results of the parallel computations

| Stage | Workers | Jobs | Splits | Closed leaves | Wall s | User CPU s | System CPU s |
|---|---:|---:|---:|---:|---:|---:|---:|
| Later successors | 5 | 91,176 | 3,478,378,787 | 3,478,378,819 | 518.06 | 2572.04 | 0.59 |
| Second successor | 5 | 13,191 | 34,530,157 | 34,530,169 | 175.58 | 878.30 | 0.49 |

Both runs exited 0. Measured utilization was 496% and 500%, respectively. The first time includes compilation and the 4,096 rational probes. These measurements describe one machine under concurrent load. No fresh serial timing baseline was taken. The largest single sign in the continuation domain had 2,527,414,925 leaves and split into 65,365 jobs.

The concatenated [parallel report](../output/parallel.txt) matches exactly the segment beginning with the first short sign and ending after the departure total in the original serial transcript. All 12 second-successor counts and depths, all 32 later counts and running depths, all seven domain totals and all seven domain maxima agree. The per-root records are in [mixed.json](../output/mixed.json) and [terminal.json](../output/terminal.json).

The [bounded tests](../reproducibility/regression.py) use budgets 7 and 31 on small domains to exercise handoffs even there. One worker and five workers gave identical records. Deliberately faulty inputs test duplicate and missing signs, count imbalance, invalid requests and worker depth failure. A temporary executable also exercises the overflow trap. No such fault injection is present in the production covered program. See the [test output](../output/regression.txt).

## Bounded checks in this edition

The [input comparison](../reproducibility/lineage.py) checks the earlier manifest, coverage inputs and results. The [evidence check](../reproducibility/evidence.py) compares all 44 signed records with the serial transcript and checks the three arithmetic ranges above. These checks detect changes in the material on which the computation depends. They cannot establish that every original inequality was correct by counting leaves.

The [signed example](../reproducibility/signed_example.py) performs limited calls to the production routines. It checks the mixed roots and their first splits, all later roots and seven support examples on each grid. The single illustrated branch in E.4 is also evaluated separately using rational numbers rounded outwards at the specified steps. In a temporary copy the test retains the original C++ check, adds a second copy that reports its intermediate comparisons, and requests one node at a time from the original subdivision. It compares both sets of contracted intervals and all 14 child boxes against the rational calculation. The [log](../output/signed_example.txt) gives the component numerators and all 29 comparisons for that path. The extra code is absent from the archived coverage inputs and from the executable used by a full run.
