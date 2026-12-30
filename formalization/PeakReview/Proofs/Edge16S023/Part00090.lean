module

public import PeakReview.Proofs.Edge16S023.Part00083

/-! Terminal root 16. The kernel checks every transition on 164,086 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S023
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_10 579 3343) (Block.part data16_11 0 2230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 579 3343 (by decide +kernel)) (Block.ok.part holds16_11 0 2230 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 2713 1209) (Block.add data16_9 (Block.part data16_10 0 579)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 2713 1209 (by decide +kernel)) (Block.ok.add holds16_9 (Block.ok.part holds16_10 0 579 (by decide +kernel))))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_7 996 2926) (Block.part data16_8 0 2713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 996 2926 (by decide +kernel)) (Block.ok.part holds16_8 0 2713 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 3343 579) (Block.add data16_6 (Block.part data16_7 0 996)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 3343 579 (by decide +kernel)) (Block.ok.add holds16_6 (Block.ok.part holds16_7 0 996 (by decide +kernel))))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 1597 2325) (Block.part data16_5 0 3343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1597 2325 (by decide +kernel)) (Block.ok.part holds16_5 0 3343 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 3740 182) (Block.add data16_3 (Block.part data16_4 0 1597)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 3740 182 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 1597 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1870 2052) (Block.part data16_2 0 3740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1870 2052 (by decide +kernel)) (Block.ok.part holds16_2 0 3740 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1870 (by decide +kernel)))

theorem holds14_15 : Block.ok 16 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_20 2449 1554) data15_21)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 2449 1554 (by decide +kernel)) holds15_21)

theorem holds14_14 : Block.ok 16 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_19 860 3142) (Block.part data15_20 0 2449))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 860 3142 (by decide +kernel)) (Block.ok.part holds15_20 0 2449 (by decide +kernel)))

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_17 3386 616) (Block.add data15_18 (Block.part data15_19 0 860)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 3386 616 (by decide +kernel)) (Block.ok.add holds15_18 (Block.ok.part holds15_19 0 860 (by decide +kernel))))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_16 1798 2205) (Block.part data15_17 0 3386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 1798 2205 (by decide +kernel)) (Block.ok.part holds15_17 0 3386 (by decide +kernel)))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_15 224 3779) (Block.part data15_16 0 1798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 224 3779 (by decide +kernel)) (Block.ok.part holds15_16 0 1798 (by decide +kernel)))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_13 2746 1257) (Block.add data15_14 (Block.part data15_15 0 224)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 2746 1257 (by decide +kernel)) (Block.ok.add holds15_14 (Block.ok.part holds15_15 0 224 (by decide +kernel))))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_12 1281 2721) (Block.part data15_13 0 2746))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 1281 2721 (by decide +kernel)) (Block.ok.part holds15_13 0 2746 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_10 3865 138) (Block.add data15_11 (Block.part data15_12 0 1281)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 3865 138 (by decide +kernel)) (Block.ok.add holds15_11 (Block.ok.part holds15_12 0 1281 (by decide +kernel))))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_9 2440 1562) (Block.part data15_10 0 3865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 2440 1562 (by decide +kernel)) (Block.ok.part holds15_10 0 3865 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_8 936 3067) (Block.part data15_9 0 2440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 936 3067 (by decide +kernel)) (Block.ok.part holds15_9 0 2440 (by decide +kernel)))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 3438 565) (Block.add data15_7 (Block.part data15_8 0 936)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 3438 565 (by decide +kernel)) (Block.ok.add holds15_7 (Block.ok.part holds15_8 0 936 (by decide +kernel))))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 1918 2085) (Block.part data15_6 0 3438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 1918 2085 (by decide +kernel)) (Block.ok.part holds15_6 0 3438 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_4 412 3590) (Block.part data15_5 0 1918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 412 3590 (by decide +kernel)) (Block.ok.part holds15_5 0 1918 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2944 1058) (Block.add data15_3 (Block.part data15_4 0 412)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2944 1058 (by decide +kernel)) (Block.ok.add holds15_3 (Block.ok.part holds15_4 0 412 (by decide +kernel))))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1458 2545) (Block.part data15_2 0 2944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1458 2545 (by decide +kernel)) (Block.ok.part holds15_2 0 2944 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1458 (by decide +kernel)))

theorem holds13_11 : Block.ok 16 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_14 2645 1288) data14_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 2645 1288 (by decide +kernel)) holds14_15)

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_13 1349 2584) (Block.part data14_14 0 2645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 1349 2584 (by decide +kernel)) (Block.ok.part holds14_14 0 2645 (by decide +kernel)))

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_12 78 3855) (Block.part data14_13 0 1349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 78 3855 (by decide +kernel)) (Block.ok.part holds14_13 0 1349 (by decide +kernel)))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_10 2650 1283) (Block.add data14_11 (Block.part data14_12 0 78)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 2650 1283 (by decide +kernel)) (Block.ok.add holds14_11 (Block.ok.part holds14_12 0 78 (by decide +kernel))))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 1264 2669) (Block.part data14_10 0 2650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 1264 2669 (by decide +kernel)) (Block.ok.part holds14_10 0 2650 (by decide +kernel)))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 3920 13) (Block.add data14_8 (Block.part data14_9 0 1264)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 3920 13 (by decide +kernel)) (Block.ok.add holds14_8 (Block.ok.part holds14_9 0 1264 (by decide +kernel))))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 2582 1351) (Block.part data14_7 0 3920))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 2582 1351 (by decide +kernel)) (Block.ok.part holds14_7 0 3920 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 1300 2633) (Block.part data14_6 0 2582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 1300 2633 (by decide +kernel)) (Block.ok.part holds14_6 0 2582 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_4 12 3921) (Block.part data14_5 0 1300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 12 3921 (by decide +kernel)) (Block.ok.part holds14_5 0 1300 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 2679 1254) (Block.add data14_3 (Block.part data14_4 0 12)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 2679 1254 (by decide +kernel)) (Block.ok.add holds14_3 (Block.ok.part holds14_4 0 12 (by decide +kernel))))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1434 2499) (Block.part data14_2 0 2679))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1434 2499 (by decide +kernel)) (Block.ok.part holds14_2 0 2679 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1434 (by decide +kernel)))

theorem holds12_10 : Block.ok 16 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_10 3694 211) data13_11)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 3694 211 (by decide +kernel)) holds13_11)

theorem holds12_9 : Block.ok 16 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_9 3501 404) (Block.part data13_10 0 3694))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 3501 404 (by decide +kernel)) (Block.ok.part holds13_10 0 3694 (by decide +kernel)))

theorem holds12_8 : Block.ok 16 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_8 3197 708) (Block.part data13_9 0 3501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 3197 708 (by decide +kernel)) (Block.ok.part holds13_9 0 3501 (by decide +kernel)))

theorem holds12_7 : Block.ok 16 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_7 2767 1138) (Block.part data13_8 0 3197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 2767 1138 (by decide +kernel)) (Block.ok.part holds13_8 0 3197 (by decide +kernel)))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_6 2397 1508) (Block.part data13_7 0 2767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 2397 1508 (by decide +kernel)) (Block.ok.part holds13_7 0 2767 (by decide +kernel)))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_5 2141 1765) (Block.part data13_6 0 2397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 2141 1765 (by decide +kernel)) (Block.ok.part holds13_6 0 2397 (by decide +kernel)))
