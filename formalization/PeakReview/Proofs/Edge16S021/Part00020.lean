module

public import PeakReview.Proofs.Edge16S021.Part00013

/-! Terminal root 16. The kernel checks every transition on 167,966 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S021
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_28 : Block.ok 16 data24_28 :=
  Block.pass (b := (Block.add (Block.part data25_24 2141 1864) (Block.part data25_25 0 2136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_24 2141 1864 (by decide +kernel)) (Block.ok.part holds25_25 0 2136 (by decide +kernel)))

theorem holds24_27 : Block.ok 16 data24_27 :=
  Block.pass (b := (Block.add (Block.part data25_23 2070 1934) (Block.part data25_24 0 2141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_23 2070 1934 (by decide +kernel)) (Block.ok.part holds25_24 0 2141 (by decide +kernel)))

theorem holds24_26 : Block.ok 16 data24_26 :=
  Block.pass (b := (Block.add (Block.part data25_22 1966 2039) (Block.part data25_23 0 2070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_22 1966 2039 (by decide +kernel)) (Block.ok.part holds25_23 0 2070 (by decide +kernel)))

theorem holds24_25 : Block.ok 16 data24_25 :=
  Block.pass (b := (Block.add (Block.part data25_21 1871 2133) (Block.part data25_22 0 1966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_21 1871 2133 (by decide +kernel)) (Block.ok.part holds25_22 0 1966 (by decide +kernel)))

theorem holds24_24 : Block.ok 16 data24_24 :=
  Block.pass (b := (Block.add (Block.part data25_20 1961 2044) (Block.part data25_21 0 1871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_20 1961 2044 (by decide +kernel)) (Block.ok.part holds25_21 0 1871 (by decide +kernel)))

theorem holds24_23 : Block.ok 16 data24_23 :=
  Block.pass (b := (Block.add (Block.part data25_19 2205 1800) (Block.part data25_20 0 1961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_19 2205 1800 (by decide +kernel)) (Block.ok.part holds25_20 0 1961 (by decide +kernel)))

theorem holds24_22 : Block.ok 16 data24_22 :=
  Block.pass (b := (Block.add (Block.part data25_18 2616 1388) (Block.part data25_19 0 2205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_18 2616 1388 (by decide +kernel)) (Block.ok.part holds25_19 0 2205 (by decide +kernel)))

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part data25_17 3224 781) (Block.part data25_18 0 2616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_17 3224 781 (by decide +kernel)) (Block.ok.part holds25_18 0 2616 (by decide +kernel)))

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part data25_16 3963 41) (Block.part data25_17 0 3224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_16 3963 41 (by decide +kernel)) (Block.ok.part holds25_17 0 3224 (by decide +kernel)))

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.part data25_16 384 3579)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_16 384 3579 (by decide +kernel))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.add (Block.part data25_15 770 3235) (Block.part data25_16 0 384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_15 770 3235 (by decide +kernel)) (Block.ok.part holds25_16 0 384 (by decide +kernel)))

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part data25_14 1283 2721) (Block.part data25_15 0 770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_14 1283 2721 (by decide +kernel)) (Block.ok.part holds25_15 0 770 (by decide +kernel)))

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part data25_13 1733 2272) (Block.part data25_14 0 1283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 1733 2272 (by decide +kernel)) (Block.ok.part holds25_14 0 1283 (by decide +kernel)))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part data25_12 2173 1831) (Block.part data25_13 0 1733))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 2173 1831 (by decide +kernel)) (Block.ok.part holds25_13 0 1733 (by decide +kernel)))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part data25_11 2642 1363) (Block.part data25_12 0 2173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 2642 1363 (by decide +kernel)) (Block.ok.part holds25_12 0 2173 (by decide +kernel)))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.add (Block.part data25_10 3051 953) (Block.part data25_11 0 2642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 3051 953 (by decide +kernel)) (Block.ok.part holds25_11 0 2642 (by decide +kernel)))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_9 3301 704) (Block.part data25_10 0 3051))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 3301 704 (by decide +kernel)) (Block.ok.part holds25_10 0 3051 (by decide +kernel)))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_8 3550 454) (Block.part data25_9 0 3301))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 3550 454 (by decide +kernel)) (Block.ok.part holds25_9 0 3301 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_7 3862 143) (Block.part data25_8 0 3550))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 3862 143 (by decide +kernel)) (Block.ok.part holds25_8 0 3550 (by decide +kernel)))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.part data25_7 443 3419)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_7 443 3419 (by decide +kernel))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_6 1340 2664) (Block.part data25_7 0 443))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 1340 2664 (by decide +kernel)) (Block.ok.part holds25_7 0 443 (by decide +kernel)))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_5 1973 2032) (Block.part data25_6 0 1340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 1973 2032 (by decide +kernel)) (Block.ok.part holds25_6 0 1340 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_4 2618 1386) (Block.part data25_5 0 1973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 2618 1386 (by decide +kernel)) (Block.ok.part holds25_5 0 1973 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_3 3540 465) (Block.part data25_4 0 2618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 3540 465 (by decide +kernel)) (Block.ok.part holds25_4 0 2618 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.part data25_3 408 3132)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_3 408 3132 (by decide +kernel))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_2 864 3140) (Block.part data25_3 0 408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 864 3140 (by decide +kernel)) (Block.ok.part holds25_3 0 408 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 1560 2445) (Block.part data25_2 0 864))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 1560 2445 (by decide +kernel)) (Block.ok.part holds25_2 0 864 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 2588 1416) (Block.part data25_1 0 1560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 2588 1416 (by decide +kernel)) (Block.ok.part holds25_1 0 1560 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 2588)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 2588 (by decide +kernel))

theorem holds23_43 : Block.ok 16 data23_43 :=
  Block.pass (b := (Block.add (Block.part data24_40 3652 371) data24_41)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_40 3652 371 (by decide +kernel)) holds24_41)

theorem holds23_42 : Block.ok 16 data23_42 :=
  Block.pass (b := (Block.add (Block.part data24_39 3449 574) (Block.part data24_40 0 3652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_39 3449 574 (by decide +kernel)) (Block.ok.part holds24_40 0 3652 (by decide +kernel)))

theorem holds23_41 : Block.ok 16 data23_41 :=
  Block.pass (b := (Block.add (Block.part data24_38 3194 829) (Block.part data24_39 0 3449))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_38 3194 829 (by decide +kernel)) (Block.ok.part holds24_39 0 3449 (by decide +kernel)))

theorem holds23_40 : Block.ok 16 data23_40 :=
  Block.pass (b := (Block.add (Block.part data24_37 2918 1105) (Block.part data24_38 0 3194))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_37 2918 1105 (by decide +kernel)) (Block.ok.part holds24_38 0 3194 (by decide +kernel)))

theorem holds23_39 : Block.ok 16 data23_39 :=
  Block.pass (b := (Block.add (Block.part data24_36 2847 1176) (Block.part data24_37 0 2918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_36 2847 1176 (by decide +kernel)) (Block.ok.part holds24_37 0 2918 (by decide +kernel)))

theorem holds23_38 : Block.ok 16 data23_38 :=
  Block.pass (b := (Block.add (Block.part data24_35 2753 1270) (Block.part data24_36 0 2847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_35 2753 1270 (by decide +kernel)) (Block.ok.part holds24_36 0 2847 (by decide +kernel)))

theorem holds23_37 : Block.ok 16 data23_37 :=
  Block.pass (b := (Block.add (Block.part data24_34 2552 1471) (Block.part data24_35 0 2753))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_34 2552 1471 (by decide +kernel)) (Block.ok.part holds24_35 0 2753 (by decide +kernel)))

theorem holds23_36 : Block.ok 16 data23_36 :=
  Block.pass (b := (Block.add (Block.part data24_33 2328 1696) (Block.part data24_34 0 2552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_33 2328 1696 (by decide +kernel)) (Block.ok.part holds24_34 0 2552 (by decide +kernel)))

theorem holds23_35 : Block.ok 16 data23_35 :=
  Block.pass (b := (Block.add (Block.part data24_32 2149 1874) (Block.part data24_33 0 2328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_32 2149 1874 (by decide +kernel)) (Block.ok.part holds24_33 0 2328 (by decide +kernel)))

theorem holds23_34 : Block.ok 16 data23_34 :=
  Block.pass (b := (Block.add (Block.part data24_31 2152 1871) (Block.part data24_32 0 2149))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_31 2152 1871 (by decide +kernel)) (Block.ok.part holds24_32 0 2149 (by decide +kernel)))

theorem holds23_33 : Block.ok 16 data23_33 :=
  Block.pass (b := (Block.add (Block.part data24_30 2077 1946) (Block.part data24_31 0 2152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_30 2077 1946 (by decide +kernel)) (Block.ok.part holds24_31 0 2152 (by decide +kernel)))

theorem holds23_32 : Block.ok 16 data23_32 :=
  Block.pass (b := (Block.add (Block.part data24_29 1947 2076) (Block.part data24_30 0 2077))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_29 1947 2076 (by decide +kernel)) (Block.ok.part holds24_30 0 2077 (by decide +kernel)))

theorem holds23_31 : Block.ok 16 data23_31 :=
  Block.pass (b := (Block.add (Block.part data24_28 1776 2247) (Block.part data24_29 0 1947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_28 1776 2247 (by decide +kernel)) (Block.ok.part holds24_29 0 1947 (by decide +kernel)))
