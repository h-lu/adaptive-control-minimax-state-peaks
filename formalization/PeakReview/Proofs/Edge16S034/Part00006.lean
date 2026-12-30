module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S034.Data

/-! Terminal root 16. The kernel checks every transition on 166,997 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S034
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

theorem holds30_0 : Block.ok 16 data30_0 :=
  Block.pass (b := data31_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds31_0

theorem holds29_2 : Block.ok 16 data29_2 :=
  Block.pass (b := (Block.part data30_0 1486 786)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 1486 786 (by decide +kernel))

theorem holds29_1 : Block.ok 16 data29_1 :=
  Block.pass (b := (Block.part data30_0 727 759)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 727 759 (by decide +kernel))

theorem holds29_0 : Block.ok 16 data29_0 :=
  Block.pass (b := (Block.part data30_0 0 727)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 0 727 (by decide +kernel))

theorem holds28_6 : Block.ok 16 data28_6 :=
  Block.pass (b := (Block.part data29_2 2098 722)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_2 2098 722 (by decide +kernel))

theorem holds28_5 : Block.ok 16 data28_5 :=
  Block.pass (b := (Block.part data29_2 1113 985)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_2 1113 985 (by decide +kernel))

theorem holds28_4 : Block.ok 16 data28_4 :=
  Block.pass (b := (Block.add (Block.part data29_1 2592 228) (Block.part data29_2 0 1113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_1 2592 228 (by decide +kernel)) (Block.ok.part holds29_2 0 1113 (by decide +kernel)))

theorem holds28_3 : Block.ok 16 data28_3 :=
  Block.pass (b := (Block.part data29_1 1403 1189)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_1 1403 1189 (by decide +kernel))

theorem holds28_2 : Block.ok 16 data28_2 :=
  Block.pass (b := (Block.part data29_1 100 1303)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_1 100 1303 (by decide +kernel))

theorem holds28_1 : Block.ok 16 data28_1 :=
  Block.pass (b := (Block.add (Block.part data29_0 1885 935) (Block.part data29_1 0 100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_0 1885 935 (by decide +kernel)) (Block.ok.part holds29_1 0 100 (by decide +kernel)))

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := (Block.part data29_0 0 1885)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 0 1885 (by decide +kernel))

theorem holds27_22 : Block.ok 16 data27_22 :=
  Block.pass (b := (Block.part data28_6 3450 547)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_6 3450 547 (by decide +kernel))

theorem holds27_21 : Block.ok 16 data27_21 :=
  Block.pass (b := (Block.part data28_6 2644 806)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_6 2644 806 (by decide +kernel))

theorem holds27_20 : Block.ok 16 data27_20 :=
  Block.pass (b := (Block.part data28_6 1449 1195)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_6 1449 1195 (by decide +kernel))

theorem holds27_19 : Block.ok 16 data27_19 :=
  Block.pass (b := (Block.part data28_6 61 1388)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_6 61 1388 (by decide +kernel))

theorem holds27_18 : Block.ok 16 data27_18 :=
  Block.pass (b := (Block.add (Block.part data28_5 2536 1461) (Block.part data28_6 0 61))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_5 2536 1461 (by decide +kernel)) (Block.ok.part holds28_6 0 61 (by decide +kernel)))

theorem holds27_17 : Block.ok 16 data27_17 :=
  Block.pass (b := (Block.part data28_5 1083 1453)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_5 1083 1453 (by decide +kernel))

theorem holds27_16 : Block.ok 16 data27_16 :=
  Block.pass (b := (Block.add (Block.part data28_4 3661 336) (Block.part data28_5 0 1083))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_4 3661 336 (by decide +kernel)) (Block.ok.part holds28_5 0 1083 (by decide +kernel)))

theorem holds27_15 : Block.ok 16 data27_15 :=
  Block.pass (b := (Block.part data28_4 2411 1250)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_4 2411 1250 (by decide +kernel))

theorem holds27_14 : Block.ok 16 data27_14 :=
  Block.pass (b := (Block.part data28_4 955 1456)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_4 955 1456 (by decide +kernel))

theorem holds27_13 : Block.ok 16 data27_13 :=
  Block.pass (b := (Block.add (Block.part data28_3 3490 506) (Block.part data28_4 0 955))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_3 3490 506 (by decide +kernel)) (Block.ok.part holds28_4 0 955 (by decide +kernel)))

theorem holds27_12 : Block.ok 16 data27_12 :=
  Block.pass (b := (Block.part data28_3 2253 1237)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_3 2253 1237 (by decide +kernel))

theorem holds27_11 : Block.ok 16 data27_11 :=
  Block.pass (b := (Block.part data28_3 975 1278)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_3 975 1278 (by decide +kernel))

theorem holds27_10 : Block.ok 16 data27_10 :=
  Block.pass (b := (Block.add (Block.part data28_2 3746 251) (Block.part data28_3 0 975))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_2 3746 251 (by decide +kernel)) (Block.ok.part holds28_3 0 975 (by decide +kernel)))

theorem holds27_9 : Block.ok 16 data27_9 :=
  Block.pass (b := (Block.part data28_2 2576 1170)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_2 2576 1170 (by decide +kernel))

theorem holds27_8 : Block.ok 16 data27_8 :=
  Block.pass (b := (Block.part data28_2 1330 1246)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_2 1330 1246 (by decide +kernel))

theorem holds27_7 : Block.ok 16 data27_7 :=
  Block.pass (b := (Block.part data28_2 117 1213)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_2 117 1213 (by decide +kernel))

theorem holds27_6 : Block.ok 16 data27_6 :=
  Block.pass (b := (Block.add (Block.part data28_1 2832 1165) (Block.part data28_2 0 117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 2832 1165 (by decide +kernel)) (Block.ok.part holds28_2 0 117 (by decide +kernel)))

theorem holds27_5 : Block.ok 16 data27_5 :=
  Block.pass (b := (Block.part data28_1 1542 1290)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_1 1542 1290 (by decide +kernel))

theorem holds27_4 : Block.ok 16 data27_4 :=
  Block.pass (b := (Block.part data28_1 462 1080)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_1 462 1080 (by decide +kernel))

theorem holds27_3 : Block.ok 16 data27_3 :=
  Block.pass (b := (Block.add (Block.part data28_0 3452 544) (Block.part data28_1 0 462))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_0 3452 544 (by decide +kernel)) (Block.ok.part holds28_1 0 462 (by decide +kernel)))

theorem holds27_2 : Block.ok 16 data27_2 :=
  Block.pass (b := (Block.part data28_0 2211 1241)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 2211 1241 (by decide +kernel))

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.part data28_0 807 1404)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 807 1404 (by decide +kernel))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 807)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 807 (by decide +kernel))

theorem holds26_33 : Block.ok 16 data26_33 :=
  Block.pass (b := (Block.part data27_22 1389 2630)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_22 1389 2630 (by decide +kernel))

theorem holds26_32 : Block.ok 16 data26_32 :=
  Block.pass (b := (Block.add (Block.part data27_21 2736 1283) (Block.part data27_22 0 1389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_21 2736 1283 (by decide +kernel)) (Block.ok.part holds27_22 0 1389 (by decide +kernel)))

theorem holds26_31 : Block.ok 16 data26_31 :=
  Block.pass (b := (Block.part data27_21 146 2590)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_21 146 2590 (by decide +kernel))

theorem holds26_30 : Block.ok 16 data26_30 :=
  Block.pass (b := (Block.add (Block.part data27_20 1645 2374) (Block.part data27_21 0 146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_20 1645 2374 (by decide +kernel)) (Block.ok.part holds27_21 0 146 (by decide +kernel)))

theorem holds26_29 : Block.ok 16 data26_29 :=
  Block.pass (b := (Block.add (Block.part data27_19 3043 976) (Block.part data27_20 0 1645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_19 3043 976 (by decide +kernel)) (Block.ok.part holds27_20 0 1645 (by decide +kernel)))

theorem holds26_28 : Block.ok 16 data26_28 :=
  Block.pass (b := (Block.part data27_19 328 2715)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_19 328 2715 (by decide +kernel))

theorem holds26_27 : Block.ok 16 data26_27 :=
  Block.pass (b := (Block.add (Block.part data27_18 1374 2645) (Block.part data27_19 0 328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_18 1374 2645 (by decide +kernel)) (Block.ok.part holds27_19 0 328 (by decide +kernel)))

theorem holds26_26 : Block.ok 16 data26_26 :=
  Block.pass (b := (Block.add (Block.part data27_17 2465 1554) (Block.part data27_18 0 1374))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_17 2465 1554 (by decide +kernel)) (Block.ok.part holds27_18 0 1374 (by decide +kernel)))

theorem holds26_25 : Block.ok 16 data26_25 :=
  Block.pass (b := (Block.add (Block.part data27_16 3485 534) (Block.part data27_17 0 2465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_16 3485 534 (by decide +kernel)) (Block.ok.part holds27_17 0 2465 (by decide +kernel)))
