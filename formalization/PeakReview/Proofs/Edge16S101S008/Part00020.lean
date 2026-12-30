module

public import PeakReview.Proofs.Edge16S101S008.Part00013

/-! Terminal root 16. The kernel checks every transition on 166,327 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds9_25 : Block.ok 16 data9_25 :=
  Block.pass (b := (Block.add (Block.part data10_18 2555 1423) (Block.part data10_19 0 1639))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_18 2555 1423 (by decide +kernel)) (Block.ok.part holds10_19 0 1639 (by decide +kernel)))

theorem holds9_24 : Block.ok 16 data9_24 :=
  Block.pass (b := (Block.add (Block.part data10_17 3538 441) (Block.part data10_18 0 2555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_17 3538 441 (by decide +kernel)) (Block.ok.part holds10_18 0 2555 (by decide +kernel)))

theorem holds9_23 : Block.ok 16 data9_23 :=
  Block.pass (b := (Block.part data10_17 643 2895)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_17 643 2895 (by decide +kernel))

theorem holds9_22 : Block.ok 16 data9_22 :=
  Block.pass (b := (Block.add (Block.part data10_16 1744 2234) (Block.part data10_17 0 643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_16 1744 2234 (by decide +kernel)) (Block.ok.part holds10_17 0 643 (by decide +kernel)))

theorem holds9_21 : Block.ok 16 data9_21 :=
  Block.pass (b := (Block.add (Block.part data10_15 3090 889) (Block.part data10_16 0 1744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_15 3090 889 (by decide +kernel)) (Block.ok.part holds10_16 0 1744 (by decide +kernel)))

theorem holds9_20 : Block.ok 16 data9_20 :=
  Block.pass (b := (Block.part data10_15 516 2574)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_15 516 2574 (by decide +kernel))

theorem holds9_19 : Block.ok 16 data9_19 :=
  Block.pass (b := (Block.add (Block.part data10_14 1682 2296) (Block.part data10_15 0 516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_14 1682 2296 (by decide +kernel)) (Block.ok.part holds10_15 0 516 (by decide +kernel)))

theorem holds9_18 : Block.ok 16 data9_18 :=
  Block.pass (b := (Block.add (Block.part data10_13 2947 1031) (Block.part data10_14 0 1682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 2947 1031 (by decide +kernel)) (Block.ok.part holds10_14 0 1682 (by decide +kernel)))

theorem holds9_17 : Block.ok 16 data9_17 :=
  Block.pass (b := (Block.part data10_13 158 2789)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_13 158 2789 (by decide +kernel))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.add (Block.part data10_12 1215 2764) (Block.part data10_13 0 158))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_12 1215 2764 (by decide +kernel)) (Block.ok.part holds10_13 0 158 (by decide +kernel)))

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_11 2186 1792) (Block.part data10_12 0 1215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 2186 1792 (by decide +kernel)) (Block.ok.part holds10_12 0 1215 (by decide +kernel)))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_10 3374 605) (Block.part data10_11 0 2186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 3374 605 (by decide +kernel)) (Block.ok.part holds10_11 0 2186 (by decide +kernel)))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.part data10_10 496 2878)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_10 496 2878 (by decide +kernel))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_9 1521 2457) (Block.part data10_10 0 496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 1521 2457 (by decide +kernel)) (Block.ok.part holds10_10 0 496 (by decide +kernel)))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_8 2405 1574) (Block.part data10_9 0 1521))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 2405 1574 (by decide +kernel)) (Block.ok.part holds10_9 0 1521 (by decide +kernel)))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_7 3334 644) (Block.part data10_8 0 2405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 3334 644 (by decide +kernel)) (Block.ok.part holds10_8 0 2405 (by decide +kernel)))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.part data10_7 199 3135)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_7 199 3135 (by decide +kernel))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_6 943 3036) (Block.part data10_7 0 199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 943 3036 (by decide +kernel)) (Block.ok.part holds10_7 0 199 (by decide +kernel)))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_5 1726 2252) (Block.part data10_6 0 943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 1726 2252 (by decide +kernel)) (Block.ok.part holds10_6 0 943 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_4 2547 1432) (Block.part data10_5 0 1726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 2547 1432 (by decide +kernel)) (Block.ok.part holds10_5 0 1726 (by decide +kernel)))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_3 3417 561) (Block.part data10_4 0 2547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3417 561 (by decide +kernel)) (Block.ok.part holds10_4 0 2547 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.part data10_3 208 3209)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 208 3209 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_2 1159 2820) (Block.part data10_3 0 208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 1159 2820 (by decide +kernel)) (Block.ok.part holds10_3 0 208 (by decide +kernel)))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_1 2148 1830) (Block.part data10_2 0 1159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 2148 1830 (by decide +kernel)) (Block.ok.part holds10_2 0 1159 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 3054 924) (Block.part data10_1 0 2148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3054 924 (by decide +kernel)) (Block.ok.part holds10_1 0 2148 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 3054)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 3054 (by decide +kernel))

theorem holds8_37 : Block.ok 16 data8_37 :=
  Block.pass (b := (Block.part data9_33 101 3874)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_33 101 3874 (by decide +kernel))

theorem holds8_36 : Block.ok 16 data8_36 :=
  Block.pass (b := (Block.add (Block.part data9_32 287 3687) (Block.part data9_33 0 101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_32 287 3687 (by decide +kernel)) (Block.ok.part holds9_33 0 101 (by decide +kernel)))

theorem holds8_35 : Block.ok 16 data8_35 :=
  Block.pass (b := (Block.add (Block.part data9_31 549 3426) (Block.part data9_32 0 287))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_31 549 3426 (by decide +kernel)) (Block.ok.part holds9_32 0 287 (by decide +kernel)))

theorem holds8_34 : Block.ok 16 data8_34 :=
  Block.pass (b := (Block.add (Block.part data9_30 783 3191) (Block.part data9_31 0 549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_30 783 3191 (by decide +kernel)) (Block.ok.part holds9_31 0 549 (by decide +kernel)))

theorem holds8_33 : Block.ok 16 data8_33 :=
  Block.pass (b := (Block.add (Block.part data9_29 955 3020) (Block.part data9_30 0 783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_29 955 3020 (by decide +kernel)) (Block.ok.part holds9_30 0 783 (by decide +kernel)))

theorem holds8_32 : Block.ok 16 data8_32 :=
  Block.pass (b := (Block.add (Block.part data9_28 1247 2727) (Block.part data9_29 0 955))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_28 1247 2727 (by decide +kernel)) (Block.ok.part holds9_29 0 955 (by decide +kernel)))

theorem holds8_31 : Block.ok 16 data8_31 :=
  Block.pass (b := (Block.add (Block.part data9_27 1578 2397) (Block.part data9_28 0 1247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_27 1578 2397 (by decide +kernel)) (Block.ok.part holds9_28 0 1247 (by decide +kernel)))

theorem holds8_30 : Block.ok 16 data8_30 :=
  Block.pass (b := (Block.add (Block.part data9_26 1859 2115) (Block.part data9_27 0 1578))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_26 1859 2115 (by decide +kernel)) (Block.ok.part holds9_27 0 1578 (by decide +kernel)))

theorem holds8_29 : Block.ok 16 data8_29 :=
  Block.pass (b := (Block.add (Block.part data9_25 2186 1788) (Block.part data9_26 0 1859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_25 2186 1788 (by decide +kernel)) (Block.ok.part holds9_26 0 1859 (by decide +kernel)))

theorem holds8_28 : Block.ok 16 data8_28 :=
  Block.pass (b := (Block.add (Block.part data9_24 2572 1403) (Block.part data9_25 0 2186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_24 2572 1403 (by decide +kernel)) (Block.ok.part holds9_25 0 2186 (by decide +kernel)))

theorem holds8_27 : Block.ok 16 data8_27 :=
  Block.pass (b := (Block.add (Block.part data9_23 3011 963) (Block.part data9_24 0 2572))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_23 3011 963 (by decide +kernel)) (Block.ok.part holds9_24 0 2572 (by decide +kernel)))

theorem holds8_26 : Block.ok 16 data8_26 :=
  Block.pass (b := (Block.add (Block.part data9_22 3500 475) (Block.part data9_23 0 3011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_22 3500 475 (by decide +kernel)) (Block.ok.part holds9_23 0 3011 (by decide +kernel)))

theorem holds8_25 : Block.ok 16 data8_25 :=
  Block.pass (b := (Block.part data9_22 7 3493)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_22 7 3493 (by decide +kernel))

theorem holds8_24 : Block.ok 16 data8_24 :=
  Block.pass (b := (Block.add (Block.part data9_21 500 3474) (Block.part data9_22 0 7))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_21 500 3474 (by decide +kernel)) (Block.ok.part holds9_22 0 7 (by decide +kernel)))

theorem holds8_23 : Block.ok 16 data8_23 :=
  Block.pass (b := (Block.add (Block.part data9_20 1020 2955) (Block.part data9_21 0 500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_20 1020 2955 (by decide +kernel)) (Block.ok.part holds9_21 0 500 (by decide +kernel)))

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.add (Block.part data9_19 1615 2359) (Block.part data9_20 0 1020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_19 1615 2359 (by decide +kernel)) (Block.ok.part holds9_20 0 1020 (by decide +kernel)))
