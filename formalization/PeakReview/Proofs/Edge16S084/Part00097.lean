module

public import PeakReview.Proofs.Edge16S084.Part00090

/-! Terminal root 16. The kernel checks every transition on 167,644 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_14 2540 1369) (Block.add data15_15 (Block.part data15_16 0 552)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 2540 1369 (by decide +kernel)) (Block.ok.add holds15_15 (Block.ok.part holds15_16 0 552 (by decide +kernel))))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_13 706 3203) (Block.part data15_14 0 2540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 706 3203 (by decide +kernel)) (Block.ok.part holds15_14 0 2540 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_11 2780 1129) (Block.add data15_12 (Block.part data15_13 0 706)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 2780 1129 (by decide +kernel)) (Block.ok.add holds15_12 (Block.ok.part holds15_13 0 706 (by decide +kernel))))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_10 946 2963) (Block.part data15_11 0 2780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 946 2963 (by decide +kernel)) (Block.ok.part holds15_11 0 2780 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_8 3046 863) (Block.add data15_9 (Block.part data15_10 0 946)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 3046 863 (by decide +kernel)) (Block.ok.add holds15_9 (Block.ok.part holds15_10 0 946 (by decide +kernel))))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_7 1258 2651) (Block.part data15_8 0 3046))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 1258 2651 (by decide +kernel)) (Block.ok.part holds15_8 0 3046 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 3416 493) (Block.add data15_6 (Block.part data15_7 0 1258)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 3416 493 (by decide +kernel)) (Block.ok.add holds15_6 (Block.ok.part holds15_7 0 1258 (by decide +kernel))))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_4 1600 2309) (Block.part data15_5 0 3416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 1600 2309 (by decide +kernel)) (Block.ok.part holds15_5 0 3416 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 3750 159) (Block.add data15_3 (Block.part data15_4 0 1600)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 3750 159 (by decide +kernel)) (Block.ok.add holds15_3 (Block.ok.part holds15_4 0 1600 (by decide +kernel))))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1919 1990) (Block.part data15_2 0 3750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1919 1990 (by decide +kernel)) (Block.ok.part holds15_2 0 3750 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1919))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1919 (by decide +kernel)))

theorem holds13_14 : Block.ok 16 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_19 2569 1401) data14_20)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_19 2569 1401 (by decide +kernel)) holds14_20)

theorem holds13_13 : Block.ok 16 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_18 1220 2750) (Block.part data14_19 0 2569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_18 1220 2750 (by decide +kernel)) (Block.ok.part holds14_19 0 2569 (by decide +kernel)))

theorem holds13_12 : Block.ok 16 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_16 3691 279) (Block.add data14_17 (Block.part data14_18 0 1220)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 3691 279 (by decide +kernel)) (Block.ok.add holds14_17 (Block.ok.part holds14_18 0 1220 (by decide +kernel))))

theorem holds13_11 : Block.ok 16 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_15 2326 1644) (Block.part data14_16 0 3691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_15 2326 1644 (by decide +kernel)) (Block.ok.part holds14_16 0 3691 (by decide +kernel)))

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_14 903 3068) (Block.part data14_15 0 2326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 903 3068 (by decide +kernel)) (Block.ok.part holds14_15 0 2326 (by decide +kernel)))

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_12 3278 692) (Block.add data14_13 (Block.part data14_14 0 903)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 3278 692 (by decide +kernel)) (Block.ok.add holds14_13 (Block.ok.part holds14_14 0 903 (by decide +kernel))))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_11 1790 2181) (Block.part data14_12 0 3278))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 1790 2181 (by decide +kernel)) (Block.ok.part holds14_12 0 3278 (by decide +kernel)))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_10 133 3837) (Block.part data14_11 0 1790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 133 3837 (by decide +kernel)) (Block.ok.part holds14_11 0 1790 (by decide +kernel)))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_8 2380 1591) (Block.add data14_9 (Block.part data14_10 0 133)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 2380 1591 (by decide +kernel)) (Block.ok.add holds14_9 (Block.ok.part holds14_10 0 133 (by decide +kernel))))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_7 675 3295) (Block.part data14_8 0 2380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 675 3295 (by decide +kernel)) (Block.ok.part holds14_8 0 2380 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 3016 955) (Block.add data14_6 (Block.part data14_7 0 675)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 3016 955 (by decide +kernel)) (Block.ok.add holds14_6 (Block.ok.part holds14_7 0 675 (by decide +kernel))))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_4 1294 2676) (Block.part data14_5 0 3016))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 1294 2676 (by decide +kernel)) (Block.ok.part holds14_5 0 3016 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 3568 403) (Block.add data14_3 (Block.part data14_4 0 1294)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 3568 403 (by decide +kernel)) (Block.ok.add holds14_3 (Block.ok.part holds14_4 0 1294 (by decide +kernel))))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1820 2150) (Block.part data14_2 0 3568))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1820 2150 (by decide +kernel)) (Block.ok.part holds14_2 0 3568 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1820 (by decide +kernel)))

theorem holds12_11 : Block.ok 16 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_13 3231 790) data13_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_13 3231 790 (by decide +kernel)) holds13_14)

theorem holds12_10 : Block.ok 16 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_12 2383 1637) (Block.part data13_13 0 3231))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_12 2383 1637 (by decide +kernel)) (Block.ok.part holds13_13 0 3231 (by decide +kernel)))

theorem holds12_9 : Block.ok 16 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_11 1572 2449) (Block.part data13_12 0 2383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 1572 2449 (by decide +kernel)) (Block.ok.part holds13_12 0 2383 (by decide +kernel)))

theorem holds12_8 : Block.ok 16 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_10 701 3319) (Block.part data13_11 0 1572))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 701 3319 (by decide +kernel)) (Block.ok.part holds13_11 0 1572 (by decide +kernel)))

theorem holds12_7 : Block.ok 16 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_8 3728 293) (Block.add data13_9 (Block.part data13_10 0 701)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 3728 293 (by decide +kernel)) (Block.ok.add holds13_9 (Block.ok.part holds13_10 0 701 (by decide +kernel))))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_7 2752 1268) (Block.part data13_8 0 3728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 2752 1268 (by decide +kernel)) (Block.ok.part holds13_8 0 3728 (by decide +kernel)))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_6 1747 2274) (Block.part data13_7 0 2752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 1747 2274 (by decide +kernel)) (Block.ok.part holds13_7 0 2752 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_5 626 3394) (Block.part data13_6 0 1747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 626 3394 (by decide +kernel)) (Block.ok.part holds13_6 0 1747 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 3556 465) (Block.add data13_4 (Block.part data13_5 0 626)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 3556 465 (by decide +kernel)) (Block.ok.add holds13_4 (Block.ok.part holds13_5 0 626 (by decide +kernel))))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 2382 1638) (Block.part data13_3 0 3556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 2382 1638 (by decide +kernel)) (Block.ok.part holds13_3 0 3556 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 1144 2877) (Block.part data13_2 0 2382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 1144 2877 (by decide +kernel)) (Block.ok.part holds13_2 0 2382 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 1144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 1144 (by decide +kernel)))

theorem holds11_10 : Block.ok 16 data11_10 :=
  Block.pass (b := (Block.part data12_11 22 4006)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_11 22 4006 (by decide +kernel))

theorem holds11_9 : Block.ok 16 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_9 3912 115) (Block.add data12_10 (Block.part data12_11 0 22)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 3912 115 (by decide +kernel)) (Block.ok.add holds12_10 (Block.ok.part holds12_11 0 22 (by decide +kernel))))

theorem holds11_8 : Block.ok 16 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_8 3693 335) (Block.part data12_9 0 3912))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 3693 335 (by decide +kernel)) (Block.ok.part holds12_9 0 3912 (by decide +kernel)))

theorem holds11_7 : Block.ok 16 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_7 3313 714) (Block.part data12_8 0 3693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 3313 714 (by decide +kernel)) (Block.ok.part holds12_8 0 3693 (by decide +kernel)))
