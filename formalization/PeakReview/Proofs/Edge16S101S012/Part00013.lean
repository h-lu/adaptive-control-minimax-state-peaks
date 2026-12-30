module

public import PeakReview.Proofs.Edge16S101S012.Part00006

/-! Terminal root 16. The kernel checks every transition on 167,241 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S012
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.add (Block.part data9_14 2056 1905) (Block.part data9_15 0 863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 2056 1905 (by decide +kernel)) (Block.ok.part holds9_15 0 863 (by decide +kernel)))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.add (Block.part data9_13 3342 618) (Block.part data9_14 0 2056))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 3342 618 (by decide +kernel)) (Block.ok.part holds9_14 0 2056 (by decide +kernel)))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.part data9_13 634 2708)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_13 634 2708 (by decide +kernel))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.add (Block.part data9_12 2020 1940) (Block.part data9_13 0 634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 2020 1940 (by decide +kernel)) (Block.ok.part holds9_13 0 634 (by decide +kernel)))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.add (Block.part data9_11 3551 410) (Block.part data9_12 0 2020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 3551 410 (by decide +kernel)) (Block.ok.part holds9_12 0 2020 (by decide +kernel)))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.part data9_11 1304 2247)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_11 1304 2247 (by decide +kernel))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_10 2916 1044) (Block.part data9_11 0 1304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 2916 1044 (by decide +kernel)) (Block.ok.part holds9_11 0 1304 (by decide +kernel)))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.part data9_10 641 2275)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_10 641 2275 (by decide +kernel))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_9 2086 1874) (Block.part data9_10 0 641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 2086 1874 (by decide +kernel)) (Block.ok.part holds9_10 0 641 (by decide +kernel)))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_8 3184 777) (Block.part data9_9 0 2086))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 3184 777 (by decide +kernel)) (Block.ok.part holds9_9 0 2086 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.part data9_8 350 2834)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_8 350 2834 (by decide +kernel))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_7 1311 2649) (Block.part data9_8 0 350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 1311 2649 (by decide +kernel)) (Block.ok.part holds9_8 0 350 (by decide +kernel)))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_6 2042 1918) (Block.part data9_7 0 1311))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 2042 1918 (by decide +kernel)) (Block.ok.part holds9_7 0 1311 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_5 2840 1121) (Block.part data9_6 0 2042))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 2840 1121 (by decide +kernel)) (Block.ok.part holds9_6 0 2042 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_4 3732 228) (Block.part data9_5 0 2840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 3732 228 (by decide +kernel)) (Block.ok.part holds9_5 0 2840 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.part data9_4 723 3009)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 723 3009 (by decide +kernel))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_3 1888 2072) (Block.part data9_4 0 723))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 1888 2072 (by decide +kernel)) (Block.ok.part holds9_4 0 723 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_2 3146 815) (Block.part data9_3 0 1888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 3146 815 (by decide +kernel)) (Block.ok.part holds9_3 0 1888 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.part data9_2 304 2842)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 304 2842 (by decide +kernel))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 1463 2497) (Block.part data9_2 0 304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1463 2497 (by decide +kernel)) (Block.ok.part holds9_2 0 304 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2676 1284) (Block.part data9_1 0 1463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2676 1284 (by decide +kernel)) (Block.ok.part holds9_1 0 1463 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2676)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2676 (by decide +kernel))

theorem holds7_29 : Block.ok 16 data7_29 :=
  Block.pass (b := (Block.part data8_25 221 3739)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_25 221 3739 (by decide +kernel))

theorem holds7_28 : Block.ok 16 data7_28 :=
  Block.pass (b := (Block.add (Block.part data8_24 552 3408) (Block.part data8_25 0 221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_24 552 3408 (by decide +kernel)) (Block.ok.part holds8_25 0 221 (by decide +kernel)))

theorem holds7_27 : Block.ok 16 data7_27 :=
  Block.pass (b := (Block.add (Block.part data8_23 948 3011) (Block.part data8_24 0 552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_23 948 3011 (by decide +kernel)) (Block.ok.part holds8_24 0 552 (by decide +kernel)))

theorem holds7_26 : Block.ok 16 data7_26 :=
  Block.pass (b := (Block.add (Block.part data8_22 1315 2645) (Block.part data8_23 0 948))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_22 1315 2645 (by decide +kernel)) (Block.ok.part holds8_23 0 948 (by decide +kernel)))

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.add (Block.part data8_21 1787 2173) (Block.part data8_22 0 1315))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_21 1787 2173 (by decide +kernel)) (Block.ok.part holds8_22 0 1315 (by decide +kernel)))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_20 2213 1746) (Block.part data8_21 0 1787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 2213 1746 (by decide +kernel)) (Block.ok.part holds8_21 0 1787 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_19 2738 1222) (Block.part data8_20 0 2213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 2738 1222 (by decide +kernel)) (Block.ok.part holds8_20 0 2213 (by decide +kernel)))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_18 3348 611) (Block.part data8_19 0 2738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 3348 611 (by decide +kernel)) (Block.ok.part holds8_19 0 2738 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.part data8_18 75 3273)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_18 75 3273 (by decide +kernel))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_17 730 3230) (Block.part data8_18 0 75))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 730 3230 (by decide +kernel)) (Block.ok.part holds8_18 0 75 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_16 1363 2597) (Block.part data8_17 0 730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 1363 2597 (by decide +kernel)) (Block.ok.part holds8_17 0 730 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_15 2107 1852) (Block.part data8_16 0 1363))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 2107 1852 (by decide +kernel)) (Block.ok.part holds8_16 0 1363 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_14 3067 893) (Block.part data8_15 0 2107))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 3067 893 (by decide +kernel)) (Block.ok.part holds8_15 0 2107 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.part data8_14 84 2983)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_14 84 2983 (by decide +kernel))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_13 915 3044) (Block.part data8_14 0 84))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 915 3044 (by decide +kernel)) (Block.ok.part holds8_14 0 84 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_12 1580 2380) (Block.part data8_13 0 915))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 1580 2380 (by decide +kernel)) (Block.ok.part holds8_13 0 915 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_11 2014 1946) (Block.part data8_12 0 1580))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 2014 1946 (by decide +kernel)) (Block.ok.part holds8_12 0 1580 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_10 2459 1500) (Block.part data8_11 0 2014))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 2459 1500 (by decide +kernel)) (Block.ok.part holds8_11 0 2014 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_9 2860 1100) (Block.part data8_10 0 2459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 2860 1100 (by decide +kernel)) (Block.ok.part holds8_10 0 2459 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_8 3251 709) (Block.part data8_9 0 2860))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 3251 709 (by decide +kernel)) (Block.ok.part holds8_9 0 2860 (by decide +kernel)))
