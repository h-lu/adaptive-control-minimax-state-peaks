module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S010.Data

/-! Terminal root 20. The kernel checks every transition on 159,914 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds34_0 : Block.ok 20 data34_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds33_0 : Block.ok 20 data33_0 :=
  Block.pass (b := data34_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds34_0

theorem holds32_0 : Block.ok 20 data32_0 :=
  Block.pass (b := data33_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds33_0

theorem holds31_0 : Block.ok 20 data31_0 :=
  Block.pass (b := data32_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds32_0

theorem holds30_0 : Block.ok 20 data30_0 :=
  Block.pass (b := data31_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds31_0

theorem holds29_0 : Block.ok 20 data29_0 :=
  Block.pass (b := data30_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds30_0

theorem holds28_0 : Block.ok 20 data28_0 :=
  Block.pass (b := data29_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds29_0

theorem holds27_2 : Block.ok 20 data27_2 :=
  Block.pass (b := (Block.part data28_0 2707 1294)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 2707 1294 (by decide +kernel))

theorem holds27_1 : Block.ok 20 data27_1 :=
  Block.pass (b := (Block.part data28_0 1046 1661)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 1046 1661 (by decide +kernel))

theorem holds27_0 : Block.ok 20 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 1046)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 1046 (by decide +kernel))

theorem holds26_4 : Block.ok 20 data26_4 :=
  Block.pass (b := (Block.part data27_2 1394 1308)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_2 1394 1308 (by decide +kernel))

theorem holds26_3 : Block.ok 20 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_1 2096 606) (Block.part data27_2 0 1394))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 2096 606 (by decide +kernel)) (Block.ok.part holds27_2 0 1394 (by decide +kernel)))

theorem holds26_2 : Block.ok 20 data26_2 :=
  Block.pass (b := (Block.part data27_1 421 1675)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_1 421 1675 (by decide +kernel))

theorem holds26_1 : Block.ok 20 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_0 1834 867) (Block.part data27_1 0 421))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 1834 867 (by decide +kernel)) (Block.ok.part holds27_1 0 421 (by decide +kernel)))

theorem holds26_0 : Block.ok 20 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 1834)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 1834 (by decide +kernel))

theorem holds25_8 : Block.ok 20 data25_8 :=
  Block.pass (b := (Block.part data26_4 1878 1766)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_4 1878 1766 (by decide +kernel))

theorem holds25_7 : Block.ok 20 data25_7 :=
  Block.pass (b := (Block.part data26_4 142 1736)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_4 142 1736 (by decide +kernel))

theorem holds25_6 : Block.ok 20 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_3 1671 1973) (Block.part data26_4 0 142))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 1671 1973 (by decide +kernel)) (Block.ok.part holds26_4 0 142 (by decide +kernel)))

theorem holds25_5 : Block.ok 20 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_2 2840 804) (Block.part data26_3 0 1671))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 2840 804 (by decide +kernel)) (Block.ok.part holds26_3 0 1671 (by decide +kernel)))

theorem holds25_4 : Block.ok 20 data25_4 :=
  Block.pass (b := (Block.part data26_2 746 2094)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_2 746 2094 (by decide +kernel))

theorem holds25_3 : Block.ok 20 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_1 2647 997) (Block.part data26_2 0 746))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 2647 997 (by decide +kernel)) (Block.ok.part holds26_2 0 746 (by decide +kernel)))

theorem holds25_2 : Block.ok 20 data25_2 :=
  Block.pass (b := (Block.part data26_1 567 2080)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_1 567 2080 (by decide +kernel))

theorem holds25_1 : Block.ok 20 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 2380 1264) (Block.part data26_1 0 567))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 2380 1264 (by decide +kernel)) (Block.ok.part holds26_1 0 567 (by decide +kernel)))

theorem holds25_0 : Block.ok 20 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 2380)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 2380 (by decide +kernel))

theorem holds24_12 : Block.ok 20 data24_12 :=
  Block.pass (b := (Block.part data25_8 692 3063)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_8 692 3063 (by decide +kernel))

theorem holds24_11 : Block.ok 20 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_7 1579 2176) (Block.part data25_8 0 692))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 1579 2176 (by decide +kernel)) (Block.ok.part holds25_8 0 692 (by decide +kernel)))

theorem holds24_10 : Block.ok 20 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_6 2581 1173) (Block.part data25_7 0 1579))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 2581 1173 (by decide +kernel)) (Block.ok.part holds25_7 0 1579 (by decide +kernel)))

theorem holds24_9 : Block.ok 20 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_5 3700 55) (Block.part data25_6 0 2581))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 3700 55 (by decide +kernel)) (Block.ok.part holds25_6 0 2581 (by decide +kernel)))

theorem holds24_8 : Block.ok 20 data24_8 :=
  Block.pass (b := (Block.part data25_5 564 3136)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_5 564 3136 (by decide +kernel))

theorem holds24_7 : Block.ok 20 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_4 1414 2340) (Block.part data25_5 0 564))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 1414 2340 (by decide +kernel)) (Block.ok.part holds25_5 0 564 (by decide +kernel)))

theorem holds24_6 : Block.ok 20 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_3 2604 1151) (Block.part data25_4 0 1414))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 2604 1151 (by decide +kernel)) (Block.ok.part holds25_4 0 1414 (by decide +kernel)))

theorem holds24_5 : Block.ok 20 data24_5 :=
  Block.pass (b := (Block.part data25_3 496 2108)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_3 496 2108 (by decide +kernel))

theorem holds24_4 : Block.ok 20 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_2 2175 1579) (Block.part data25_3 0 496))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 2175 1579 (by decide +kernel)) (Block.ok.part holds25_3 0 496 (by decide +kernel)))

theorem holds24_3 : Block.ok 20 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_1 3163 592) (Block.part data25_2 0 2175))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 3163 592 (by decide +kernel)) (Block.ok.part holds25_2 0 2175 (by decide +kernel)))

theorem holds24_2 : Block.ok 20 data24_2 :=
  Block.pass (b := (Block.part data25_1 685 2478)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_1 685 2478 (by decide +kernel))

theorem holds24_1 : Block.ok 20 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 1746 2008) (Block.part data25_1 0 685))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 1746 2008 (by decide +kernel)) (Block.ok.part holds25_1 0 685 (by decide +kernel)))

theorem holds24_0 : Block.ok 20 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 1746)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 1746 (by decide +kernel))

theorem holds23_16 : Block.ok 20 data23_16 :=
  Block.pass (b := (Block.part data24_12 222 3693)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_12 222 3693 (by decide +kernel))

theorem holds23_15 : Block.ok 20 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_11 780 3134) (Block.part data24_12 0 222))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 780 3134 (by decide +kernel)) (Block.ok.part holds24_12 0 222 (by decide +kernel)))

theorem holds23_14 : Block.ok 20 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_10 1577 2338) (Block.part data24_11 0 780))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 1577 2338 (by decide +kernel)) (Block.ok.part holds24_11 0 780 (by decide +kernel)))

theorem holds23_13 : Block.ok 20 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_9 2355 1559) (Block.part data24_10 0 1577))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 2355 1559 (by decide +kernel)) (Block.ok.part holds24_10 0 1577 (by decide +kernel)))

theorem holds23_12 : Block.ok 20 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_8 3108 806) (Block.part data24_9 0 2355))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 3108 806 (by decide +kernel)) (Block.ok.part holds24_9 0 2355 (by decide +kernel)))

theorem holds23_11 : Block.ok 20 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_7 3446 469) (Block.part data24_8 0 3108))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 3446 469 (by decide +kernel)) (Block.ok.part holds24_8 0 3108 (by decide +kernel)))

theorem holds23_10 : Block.ok 20 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_6 3885 29) (Block.part data24_7 0 3446))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 3885 29 (by decide +kernel)) (Block.ok.part holds24_7 0 3446 (by decide +kernel)))

theorem holds23_9 : Block.ok 20 data23_9 :=
  Block.pass (b := (Block.part data24_6 531 3354)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_6 531 3354 (by decide +kernel))

theorem holds23_8 : Block.ok 20 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_5 1406 2509) (Block.part data24_6 0 531))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 1406 2509 (by decide +kernel)) (Block.ok.part holds24_6 0 531 (by decide +kernel)))

theorem holds23_7 : Block.ok 20 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_4 2357 1557) (Block.part data24_5 0 1406))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 2357 1557 (by decide +kernel)) (Block.ok.part holds24_5 0 1406 (by decide +kernel)))
