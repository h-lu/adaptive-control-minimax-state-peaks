module

public import PeakReview.Proofs.Edge16S110S008.Part00006

/-! Terminal root 16. The kernel checks every transition on 167,071 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 2393)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 2393 (by decide +kernel))

theorem holds9_25 : Block.ok 16 data9_25 :=
  Block.pass (b := (Block.part data10_16 1875 1933)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_16 1875 1933 (by decide +kernel))

theorem holds9_24 : Block.ok 16 data9_24 :=
  Block.pass (b := (Block.add (Block.part data10_15 3624 183) (Block.part data10_16 0 1875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_15 3624 183 (by decide +kernel)) (Block.ok.part holds10_16 0 1875 (by decide +kernel)))

theorem holds9_23 : Block.ok 16 data9_23 :=
  Block.pass (b := (Block.part data10_15 1433 2191)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_15 1433 2191 (by decide +kernel))

theorem holds9_22 : Block.ok 16 data9_22 :=
  Block.pass (b := (Block.add (Block.part data10_14 2878 929) (Block.part data10_15 0 1433))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_14 2878 929 (by decide +kernel)) (Block.ok.part holds10_15 0 1433 (by decide +kernel)))

theorem holds9_21 : Block.ok 16 data9_21 :=
  Block.pass (b := (Block.part data10_14 426 2452)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_14 426 2452 (by decide +kernel))

theorem holds9_20 : Block.ok 16 data9_20 :=
  Block.pass (b := (Block.add (Block.part data10_13 1604 2204) (Block.part data10_14 0 426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 1604 2204 (by decide +kernel)) (Block.ok.part holds10_14 0 426 (by decide +kernel)))

theorem holds9_19 : Block.ok 16 data9_19 :=
  Block.pass (b := (Block.add (Block.part data10_12 2510 1297) (Block.part data10_13 0 1604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_12 2510 1297 (by decide +kernel)) (Block.ok.part holds10_13 0 1604 (by decide +kernel)))

theorem holds9_18 : Block.ok 16 data9_18 :=
  Block.pass (b := (Block.add (Block.part data10_11 3464 343) (Block.part data10_12 0 2510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 3464 343 (by decide +kernel)) (Block.ok.part holds10_12 0 2510 (by decide +kernel)))

theorem holds9_17 : Block.ok 16 data9_17 :=
  Block.pass (b := (Block.part data10_11 915 2549)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_11 915 2549 (by decide +kernel))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.add (Block.part data10_10 2195 1613) (Block.part data10_11 0 915))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 2195 1613 (by decide +kernel)) (Block.ok.part holds10_11 0 915 (by decide +kernel)))

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_9 3437 370) (Block.part data10_10 0 2195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 3437 370 (by decide +kernel)) (Block.ok.part holds10_10 0 2195 (by decide +kernel)))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.part data10_9 1006 2431)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_9 1006 2431 (by decide +kernel))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_8 2495 1312) (Block.part data10_9 0 1006))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 2495 1312 (by decide +kernel)) (Block.ok.part holds10_9 0 1006 (by decide +kernel)))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.part data10_8 168 2327)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_8 168 2327 (by decide +kernel))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_7 1739 2068) (Block.part data10_8 0 168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 1739 2068 (by decide +kernel)) (Block.ok.part holds10_8 0 168 (by decide +kernel)))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_6 3072 736) (Block.part data10_7 0 1739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 3072 736 (by decide +kernel)) (Block.ok.part holds10_7 0 1739 (by decide +kernel)))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.part data10_6 471 2601)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 471 2601 (by decide +kernel))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_5 1732 2075) (Block.part data10_6 0 471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 1732 2075 (by decide +kernel)) (Block.ok.part holds10_6 0 471 (by decide +kernel)))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_4 2906 901) (Block.part data10_5 0 1732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 2906 901 (by decide +kernel)) (Block.ok.part holds10_5 0 1732 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.part data10_4 447 2459)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 447 2459 (by decide +kernel))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_3 1730 2078) (Block.part data10_4 0 447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 1730 2078 (by decide +kernel)) (Block.ok.part holds10_4 0 447 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_2 2987 820) (Block.part data10_3 0 1730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2987 820 (by decide +kernel)) (Block.ok.part holds10_3 0 1730 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_2 382 2605)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 382 2605 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_1 1534 2273) (Block.part data10_2 0 382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 1534 2273 (by decide +kernel)) (Block.ok.part holds10_2 0 382 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 2609 1198) (Block.part data10_1 0 1534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2609 1198 (by decide +kernel)) (Block.ok.part holds10_1 0 1534 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 2609)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 2609 (by decide +kernel))

theorem holds8_34 : Block.ok 16 data8_34 :=
  Block.pass (b := (Block.part data9_25 1216 2748)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_25 1216 2748 (by decide +kernel))

theorem holds8_33 : Block.ok 16 data8_33 :=
  Block.pass (b := (Block.add (Block.part data9_24 2483 1481) (Block.part data9_25 0 1216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_24 2483 1481 (by decide +kernel)) (Block.ok.part holds9_25 0 1216 (by decide +kernel)))

theorem holds8_32 : Block.ok 16 data8_32 :=
  Block.pass (b := (Block.add (Block.part data9_23 3691 272) (Block.part data9_24 0 2483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_23 3691 272 (by decide +kernel)) (Block.ok.part holds9_24 0 2483 (by decide +kernel)))

theorem holds8_31 : Block.ok 16 data8_31 :=
  Block.pass (b := (Block.part data9_23 940 2751)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_23 940 2751 (by decide +kernel))

theorem holds8_30 : Block.ok 16 data8_30 :=
  Block.pass (b := (Block.add (Block.part data9_22 2252 1712) (Block.part data9_23 0 940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_22 2252 1712 (by decide +kernel)) (Block.ok.part holds9_23 0 940 (by decide +kernel)))

theorem holds8_29 : Block.ok 16 data8_29 :=
  Block.pass (b := (Block.add (Block.part data9_21 3633 330) (Block.part data9_22 0 2252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_21 3633 330 (by decide +kernel)) (Block.ok.part holds9_22 0 2252 (by decide +kernel)))

theorem holds8_28 : Block.ok 16 data8_28 :=
  Block.pass (b := (Block.part data9_21 1046 2587)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_21 1046 2587 (by decide +kernel))

theorem holds8_27 : Block.ok 16 data8_27 :=
  Block.pass (b := (Block.add (Block.part data9_20 2349 1615) (Block.part data9_21 0 1046))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_20 2349 1615 (by decide +kernel)) (Block.ok.part holds9_21 0 1046 (by decide +kernel)))

theorem holds8_26 : Block.ok 16 data8_26 :=
  Block.pass (b := (Block.add (Block.part data9_19 3449 515) (Block.part data9_20 0 2349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_19 3449 515 (by decide +kernel)) (Block.ok.part holds9_20 0 2349 (by decide +kernel)))

theorem holds8_25 : Block.ok 16 data8_25 :=
  Block.pass (b := (Block.part data9_19 340 3109)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_19 340 3109 (by decide +kernel))

theorem holds8_24 : Block.ok 16 data8_24 :=
  Block.pass (b := (Block.add (Block.part data9_18 1115 2848) (Block.part data9_19 0 340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_18 1115 2848 (by decide +kernel)) (Block.ok.part holds9_19 0 340 (by decide +kernel)))

theorem holds8_23 : Block.ok 16 data8_23 :=
  Block.pass (b := (Block.add (Block.part data9_17 2094 1870) (Block.part data9_18 0 1115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 2094 1870 (by decide +kernel)) (Block.ok.part holds9_18 0 1115 (by decide +kernel)))

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.add (Block.part data9_16 3185 778) (Block.part data9_17 0 2094))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 3185 778 (by decide +kernel)) (Block.ok.part holds9_17 0 2094 (by decide +kernel)))

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.part data9_16 292 2893)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_16 292 2893 (by decide +kernel))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.add (Block.part data9_15 1508 2456) (Block.part data9_16 0 292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 1508 2456 (by decide +kernel)) (Block.ok.part holds9_16 0 292 (by decide +kernel)))
