module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S108.Data

/-! Terminal root 16. The kernel checks every transition on 164,541 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S108
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds33_0 : Block.ok 16 data33_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds32_0 : Block.ok 16 data32_0 :=
  Block.pass (b := data33_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds33_0

theorem holds31_0 : Block.ok 16 data31_0 :=
  Block.pass (b := data32_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds32_0

theorem holds30_2 : Block.ok 16 data30_2 :=
  Block.pass (b := (Block.part data31_0 1100 593)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 1100 593 (by decide +kernel))

theorem holds30_1 : Block.ok 16 data30_1 :=
  Block.pass (b := (Block.part data31_0 671 429)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 671 429 (by decide +kernel))

theorem holds30_0 : Block.ok 16 data30_0 :=
  Block.pass (b := (Block.part data31_0 0 671)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 0 671 (by decide +kernel))

theorem holds29_9 : Block.ok 16 data29_9 :=
  Block.pass (b := (Block.part data30_2 1705 1279)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_2 1705 1279 (by decide +kernel))

theorem holds29_8 : Block.ok 16 data29_8 :=
  Block.pass (b := (Block.part data30_2 734 971)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_2 734 971 (by decide +kernel))

theorem holds29_7 : Block.ok 16 data29_7 :=
  Block.pass (b := (Block.add (Block.part data30_1 2659 324) (Block.part data30_2 0 734))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_1 2659 324 (by decide +kernel)) (Block.ok.part holds30_2 0 734 (by decide +kernel)))

theorem holds29_6 : Block.ok 16 data29_6 :=
  Block.pass (b := (Block.part data30_1 2054 605)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_1 2054 605 (by decide +kernel))

theorem holds29_5 : Block.ok 16 data29_5 :=
  Block.pass (b := (Block.part data30_1 1222 832)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_1 1222 832 (by decide +kernel))

theorem holds29_4 : Block.ok 16 data29_4 :=
  Block.pass (b := (Block.part data30_1 309 913)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_1 309 913 (by decide +kernel))

theorem holds29_3 : Block.ok 16 data29_3 :=
  Block.pass (b := (Block.add (Block.part data30_0 2433 550) (Block.part data30_1 0 309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_0 2433 550 (by decide +kernel)) (Block.ok.part holds30_1 0 309 (by decide +kernel)))

theorem holds29_2 : Block.ok 16 data29_2 :=
  Block.pass (b := (Block.part data30_0 1641 792)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 1641 792 (by decide +kernel))

theorem holds29_1 : Block.ok 16 data29_1 :=
  Block.pass (b := (Block.part data30_0 778 863)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 778 863 (by decide +kernel))

theorem holds29_0 : Block.ok 16 data29_0 :=
  Block.pass (b := (Block.part data30_0 0 778)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 0 778 (by decide +kernel))

theorem holds28_18 : Block.ok 16 data28_18 :=
  Block.pass (b := (Block.part data29_9 2234 1510)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_9 2234 1510 (by decide +kernel))

theorem holds28_17 : Block.ok 16 data28_17 :=
  Block.pass (b := (Block.part data29_9 33 2201)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_9 33 2201 (by decide +kernel))

theorem holds28_16 : Block.ok 16 data28_16 :=
  Block.pass (b := (Block.add (Block.part data29_8 1773 1970) (Block.part data29_9 0 33))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_8 1773 1970 (by decide +kernel)) (Block.ok.part holds29_9 0 33 (by decide +kernel)))

theorem holds28_15 : Block.ok 16 data28_15 :=
  Block.pass (b := (Block.add (Block.part data29_7 3681 62) (Block.part data29_8 0 1773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_7 3681 62 (by decide +kernel)) (Block.ok.part holds29_8 0 1773 (by decide +kernel)))

theorem holds28_14 : Block.ok 16 data28_14 :=
  Block.pass (b := (Block.part data29_7 1850 1831)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_7 1850 1831 (by decide +kernel))

theorem holds28_13 : Block.ok 16 data28_13 :=
  Block.pass (b := (Block.part data29_7 279 1571)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_7 279 1571 (by decide +kernel))

theorem holds28_12 : Block.ok 16 data28_12 :=
  Block.pass (b := (Block.add (Block.part data29_6 2410 1333) (Block.part data29_7 0 279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_6 2410 1333 (by decide +kernel)) (Block.ok.part holds29_7 0 279 (by decide +kernel)))

theorem holds28_11 : Block.ok 16 data28_11 :=
  Block.pass (b := (Block.part data29_6 550 1860)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_6 550 1860 (by decide +kernel))

theorem holds28_10 : Block.ok 16 data28_10 :=
  Block.pass (b := (Block.add (Block.part data29_5 2068 1675) (Block.part data29_6 0 550))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_5 2068 1675 (by decide +kernel)) (Block.ok.part holds29_6 0 550 (by decide +kernel)))

theorem holds28_9 : Block.ok 16 data28_9 :=
  Block.pass (b := (Block.add (Block.part data29_4 3458 285) (Block.part data29_5 0 2068))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_4 3458 285 (by decide +kernel)) (Block.ok.part holds29_5 0 2068 (by decide +kernel)))

theorem holds28_8 : Block.ok 16 data28_8 :=
  Block.pass (b := (Block.part data29_4 959 2499)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_4 959 2499 (by decide +kernel))

theorem holds28_7 : Block.ok 16 data28_7 :=
  Block.pass (b := (Block.add (Block.part data29_3 2247 1496) (Block.part data29_4 0 959))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_3 2247 1496 (by decide +kernel)) (Block.ok.part holds29_4 0 959 (by decide +kernel)))

theorem holds28_6 : Block.ok 16 data28_6 :=
  Block.pass (b := (Block.part data29_3 302 1945)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_3 302 1945 (by decide +kernel))

theorem holds28_5 : Block.ok 16 data28_5 :=
  Block.pass (b := (Block.add (Block.part data29_2 2302 1441) (Block.part data29_3 0 302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_2 2302 1441 (by decide +kernel)) (Block.ok.part holds29_3 0 302 (by decide +kernel)))

theorem holds28_4 : Block.ok 16 data28_4 :=
  Block.pass (b := (Block.part data29_2 323 1979)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_2 323 1979 (by decide +kernel))

theorem holds28_3 : Block.ok 16 data28_3 :=
  Block.pass (b := (Block.add (Block.part data29_1 2085 1658) (Block.part data29_2 0 323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_1 2085 1658 (by decide +kernel)) (Block.ok.part holds29_2 0 323 (by decide +kernel)))

theorem holds28_2 : Block.ok 16 data28_2 :=
  Block.pass (b := (Block.add (Block.part data29_0 3739 4) (Block.part data29_1 0 2085))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_0 3739 4 (by decide +kernel)) (Block.ok.part holds29_1 0 2085 (by decide +kernel)))

theorem holds28_1 : Block.ok 16 data28_1 :=
  Block.pass (b := (Block.part data29_0 1691 2048)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 1691 2048 (by decide +kernel))

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := (Block.part data29_0 0 1691)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 0 1691 (by decide +kernel))

theorem holds27_25 : Block.ok 16 data27_25 :=
  Block.pass (b := (Block.part data28_18 2905 1122)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_18 2905 1122 (by decide +kernel))

theorem holds27_24 : Block.ok 16 data27_24 :=
  Block.pass (b := (Block.part data28_18 1408 1497)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_18 1408 1497 (by decide +kernel))

theorem holds27_23 : Block.ok 16 data27_23 :=
  Block.pass (b := (Block.add (Block.part data28_17 3338 688) (Block.part data28_18 0 1408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_17 3338 688 (by decide +kernel)) (Block.ok.part holds28_18 0 1408 (by decide +kernel)))

theorem holds27_22 : Block.ok 16 data27_22 :=
  Block.pass (b := (Block.part data28_17 313 3025)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_17 313 3025 (by decide +kernel))

theorem holds27_21 : Block.ok 16 data27_21 :=
  Block.pass (b := (Block.add (Block.part data28_16 944 3082) (Block.part data28_17 0 313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_16 944 3082 (by decide +kernel)) (Block.ok.part holds28_17 0 313 (by decide +kernel)))

theorem holds27_20 : Block.ok 16 data27_20 :=
  Block.pass (b := (Block.add (Block.part data28_15 1756 2270) (Block.part data28_16 0 944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_15 1756 2270 (by decide +kernel)) (Block.ok.part holds28_16 0 944 (by decide +kernel)))

theorem holds27_19 : Block.ok 16 data27_19 :=
  Block.pass (b := (Block.add (Block.part data28_14 2590 1437) (Block.part data28_15 0 1756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_14 2590 1437 (by decide +kernel)) (Block.ok.part holds28_15 0 1756 (by decide +kernel)))

theorem holds27_18 : Block.ok 16 data27_18 :=
  Block.pass (b := (Block.add (Block.part data28_13 3536 490) (Block.part data28_14 0 2590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_13 3536 490 (by decide +kernel)) (Block.ok.part holds28_14 0 2590 (by decide +kernel)))

theorem holds27_17 : Block.ok 16 data27_17 :=
  Block.pass (b := (Block.part data28_13 708 2828)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_13 708 2828 (by decide +kernel))

theorem holds27_16 : Block.ok 16 data27_16 :=
  Block.pass (b := (Block.add (Block.part data28_12 2129 1897) (Block.part data28_13 0 708))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_12 2129 1897 (by decide +kernel)) (Block.ok.part holds28_13 0 708 (by decide +kernel)))
