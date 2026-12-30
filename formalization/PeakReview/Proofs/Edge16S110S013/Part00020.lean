module

public import PeakReview.Proofs.Edge16S110S013.Part00013

/-! Terminal root 16. The kernel checks every transition on 165,991 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.part data9_2 279 2722)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 279 2722 (by decide +kernel))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 1487 2453) (Block.part data9_2 0 279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1487 2453 (by decide +kernel)) (Block.ok.part holds9_2 0 279 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2714 1225) (Block.part data9_1 0 1487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2714 1225 (by decide +kernel)) (Block.ok.part holds9_1 0 1487 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2714)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2714 (by decide +kernel))

theorem holds7_39 : Block.ok 16 data7_39 :=
  Block.pass (b := (Block.add (Block.part data8_37 3922 103) data8_38)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_37 3922 103 (by decide +kernel)) holds8_38)

theorem holds7_38 : Block.ok 16 data7_38 :=
  Block.pass (b := (Block.add (Block.part data8_36 3926 99) (Block.part data8_37 0 3922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_36 3926 99 (by decide +kernel)) (Block.ok.part holds8_37 0 3922 (by decide +kernel)))

theorem holds7_37 : Block.ok 16 data7_37 :=
  Block.pass (b := (Block.part data8_36 5 3921)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_36 5 3921 (by decide +kernel))

theorem holds7_36 : Block.ok 16 data7_36 :=
  Block.pass (b := (Block.add (Block.part data8_35 14 4011) (Block.part data8_36 0 5))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_35 14 4011 (by decide +kernel)) (Block.ok.part holds8_36 0 5 (by decide +kernel)))

theorem holds7_35 : Block.ok 16 data7_35 :=
  Block.pass (b := (Block.add (Block.part data8_33 3934 91) (Block.add data8_34 (Block.part data8_35 0 14)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_33 3934 91 (by decide +kernel)) (Block.ok.add holds8_34 (Block.ok.part holds8_35 0 14 (by decide +kernel))))

theorem holds7_34 : Block.ok 16 data7_34 :=
  Block.pass (b := (Block.add (Block.part data8_32 3898 127) (Block.part data8_33 0 3934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_32 3898 127 (by decide +kernel)) (Block.ok.part holds8_33 0 3934 (by decide +kernel)))

theorem holds7_33 : Block.ok 16 data7_33 :=
  Block.pass (b := (Block.add (Block.part data8_31 3957 68) (Block.part data8_32 0 3898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_31 3957 68 (by decide +kernel)) (Block.ok.part holds8_32 0 3898 (by decide +kernel)))

theorem holds7_32 : Block.ok 16 data7_32 :=
  Block.pass (b := (Block.add (Block.part data8_30 3935 90) (Block.part data8_31 0 3957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_30 3935 90 (by decide +kernel)) (Block.ok.part holds8_31 0 3957 (by decide +kernel)))

theorem holds7_31 : Block.ok 16 data7_31 :=
  Block.pass (b := (Block.add (Block.part data8_29 3923 102) (Block.part data8_30 0 3935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_29 3923 102 (by decide +kernel)) (Block.ok.part holds8_30 0 3935 (by decide +kernel)))

theorem holds7_30 : Block.ok 16 data7_30 :=
  Block.pass (b := (Block.part data8_29 35 3888)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_29 35 3888 (by decide +kernel))

theorem holds7_29 : Block.ok 16 data7_29 :=
  Block.pass (b := (Block.add (Block.part data8_28 241 3784) (Block.part data8_29 0 35))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_28 241 3784 (by decide +kernel)) (Block.ok.part holds8_29 0 35 (by decide +kernel)))

theorem holds7_28 : Block.ok 16 data7_28 :=
  Block.pass (b := (Block.add (Block.part data8_27 481 3544) (Block.part data8_28 0 241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_27 481 3544 (by decide +kernel)) (Block.ok.part holds8_28 0 241 (by decide +kernel)))

theorem holds7_27 : Block.ok 16 data7_27 :=
  Block.pass (b := (Block.add (Block.part data8_26 668 3357) (Block.part data8_27 0 481))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_26 668 3357 (by decide +kernel)) (Block.ok.part holds8_27 0 481 (by decide +kernel)))

theorem holds7_26 : Block.ok 16 data7_26 :=
  Block.pass (b := (Block.add (Block.part data8_25 832 3193) (Block.part data8_26 0 668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_25 832 3193 (by decide +kernel)) (Block.ok.part holds8_26 0 668 (by decide +kernel)))

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.add (Block.part data8_24 969 3056) (Block.part data8_25 0 832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_24 969 3056 (by decide +kernel)) (Block.ok.part holds8_25 0 832 (by decide +kernel)))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_23 1096 2929) (Block.part data8_24 0 969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_23 1096 2929 (by decide +kernel)) (Block.ok.part holds8_24 0 969 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_22 1362 2663) (Block.part data8_23 0 1096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_22 1362 2663 (by decide +kernel)) (Block.ok.part holds8_23 0 1096 (by decide +kernel)))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_21 1559 2466) (Block.part data8_22 0 1362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_21 1559 2466 (by decide +kernel)) (Block.ok.part holds8_22 0 1362 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_20 1547 2478) (Block.part data8_21 0 1559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 1547 2478 (by decide +kernel)) (Block.ok.part holds8_21 0 1559 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_19 1442 2583) (Block.part data8_20 0 1547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 1442 2583 (by decide +kernel)) (Block.ok.part holds8_20 0 1547 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_18 1468 2557) (Block.part data8_19 0 1442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 1468 2557 (by decide +kernel)) (Block.ok.part holds8_19 0 1442 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_17 1478 2547) (Block.part data8_18 0 1468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 1478 2547 (by decide +kernel)) (Block.ok.part holds8_18 0 1468 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_16 1506 2519) (Block.part data8_17 0 1478))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 1506 2519 (by decide +kernel)) (Block.ok.part holds8_17 0 1478 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_15 1550 2475) (Block.part data8_16 0 1506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 1550 2475 (by decide +kernel)) (Block.ok.part holds8_16 0 1506 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_14 1695 2330) (Block.part data8_15 0 1550))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 1695 2330 (by decide +kernel)) (Block.ok.part holds8_15 0 1550 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_13 1750 2275) (Block.part data8_14 0 1695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 1750 2275 (by decide +kernel)) (Block.ok.part holds8_14 0 1695 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_12 1843 2182) (Block.part data8_13 0 1750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 1843 2182 (by decide +kernel)) (Block.ok.part holds8_13 0 1750 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_11 1939 2086) (Block.part data8_12 0 1843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 1939 2086 (by decide +kernel)) (Block.ok.part holds8_12 0 1843 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_10 1951 2074) (Block.part data8_11 0 1939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 1951 2074 (by decide +kernel)) (Block.ok.part holds8_11 0 1939 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_9 2063 1962) (Block.part data8_10 0 1951))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 2063 1962 (by decide +kernel)) (Block.ok.part holds8_10 0 1951 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_8 2292 1733) (Block.part data8_9 0 2063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 2292 1733 (by decide +kernel)) (Block.ok.part holds8_9 0 2063 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_7 2443 1582) (Block.part data8_8 0 2292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 2443 1582 (by decide +kernel)) (Block.ok.part holds8_8 0 2292 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_6 2616 1409) (Block.part data8_7 0 2443))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 2616 1409 (by decide +kernel)) (Block.ok.part holds8_7 0 2443 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_5 2702 1323) (Block.part data8_6 0 2616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 2702 1323 (by decide +kernel)) (Block.ok.part holds8_6 0 2616 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_4 2828 1197) (Block.part data8_5 0 2702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 2828 1197 (by decide +kernel)) (Block.ok.part holds8_5 0 2702 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_3 3151 874) (Block.part data8_4 0 2828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 3151 874 (by decide +kernel)) (Block.ok.part holds8_4 0 2828 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 3476 549) (Block.part data8_3 0 3151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 3476 549 (by decide +kernel)) (Block.ok.part holds8_3 0 3151 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 3672 353) (Block.part data8_2 0 3476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3672 353 (by decide +kernel)) (Block.ok.part holds8_2 0 3476 (by decide +kernel)))
