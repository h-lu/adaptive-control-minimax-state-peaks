module

public import PeakReview.Proofs.Edge16S025.Part00006

/-! Terminal root 16. The kernel checks every transition on 162,235 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S025
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 3012 718) (Block.part data24_1 0 2624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 3012 718 (by decide +kernel)) (Block.ok.part holds24_1 0 2624 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 3012)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 3012 (by decide +kernel))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.part data23_9 573 3228)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_9 573 3228 (by decide +kernel))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_8 1082 2719) (Block.part data23_9 0 573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 1082 2719 (by decide +kernel)) (Block.ok.part holds23_9 0 573 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_7 1471 2330) (Block.part data23_8 0 1082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 1471 2330 (by decide +kernel)) (Block.ok.part holds23_8 0 1082 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_6 1884 1917) (Block.part data23_7 0 1471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 1884 1917 (by decide +kernel)) (Block.ok.part holds23_7 0 1471 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_5 2228 1573) (Block.part data23_6 0 1884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 2228 1573 (by decide +kernel)) (Block.ok.part holds23_6 0 1884 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 2452 1349) (Block.part data23_5 0 2228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 2452 1349 (by decide +kernel)) (Block.ok.part holds23_5 0 2228 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 2513 1288) (Block.part data23_4 0 2452))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2513 1288 (by decide +kernel)) (Block.ok.part holds23_4 0 2452 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 2679 1122) (Block.part data23_3 0 2513))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2679 1122 (by decide +kernel)) (Block.ok.part holds23_3 0 2513 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 2719 1082) (Block.part data23_2 0 2679))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 2719 1082 (by decide +kernel)) (Block.ok.part holds23_2 0 2679 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2928 873) (Block.part data23_1 0 2719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2928 873 (by decide +kernel)) (Block.ok.part holds23_1 0 2719 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2928)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2928 (by decide +kernel))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.part data22_10 1338 2549)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_10 1338 2549 (by decide +kernel))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_9 2777 1110) (Block.part data22_10 0 1338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 2777 1110 (by decide +kernel)) (Block.ok.part holds22_10 0 1338 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.part data22_9 112 2665)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_9 112 2665 (by decide +kernel))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_8 1080 2806) (Block.part data22_9 0 112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1080 2806 (by decide +kernel)) (Block.ok.part holds22_9 0 112 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_7 2364 1523) (Block.part data22_8 0 1080))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2364 1523 (by decide +kernel)) (Block.ok.part holds22_8 0 1080 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_6 3748 139) (Block.part data22_7 0 2364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 3748 139 (by decide +kernel)) (Block.ok.part holds22_7 0 2364 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.part data22_6 881 2867)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_6 881 2867 (by decide +kernel))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_5 1880 2006) (Block.part data22_6 0 881))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1880 2006 (by decide +kernel)) (Block.ok.part holds22_6 0 881 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_4 2958 929) (Block.part data22_5 0 1880))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 2958 929 (by decide +kernel)) (Block.ok.part holds22_5 0 1880 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_3 3712 175) (Block.part data22_4 0 2958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 3712 175 (by decide +kernel)) (Block.ok.part holds22_4 0 2958 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.part data22_3 560 3152)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_3 560 3152 (by decide +kernel))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 1467 2419) (Block.part data22_3 0 560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 1467 2419 (by decide +kernel)) (Block.ok.part holds22_3 0 560 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 2220 1667) (Block.part data22_2 0 1467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2220 1667 (by decide +kernel)) (Block.ok.part holds22_2 0 1467 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2906 980) (Block.part data22_1 0 2220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2906 980 (by decide +kernel)) (Block.ok.part holds22_1 0 2220 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2906)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2906 (by decide +kernel))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.part data21_14 1201 2618)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_14 1201 2618 (by decide +kernel))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_13 2366 1453) (Block.part data21_14 0 1201))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2366 1453 (by decide +kernel)) (Block.ok.part holds21_14 0 1201 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_12 3357 462) (Block.part data21_13 0 2366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 3357 462 (by decide +kernel)) (Block.ok.part holds21_13 0 2366 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.part data21_12 418 2939)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_12 418 2939 (by decide +kernel))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_11 1213 2606) (Block.part data21_12 0 418))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 1213 2606 (by decide +kernel)) (Block.ok.part holds21_12 0 418 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_10 2120 1699) (Block.part data21_11 0 1213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2120 1699 (by decide +kernel)) (Block.ok.part holds21_11 0 1213 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_9 2936 883) (Block.part data21_10 0 2120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2936 883 (by decide +kernel)) (Block.ok.part holds21_10 0 2120 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_8 3719 100) (Block.part data21_9 0 2936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 3719 100 (by decide +kernel)) (Block.ok.part holds21_9 0 2936 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.part data21_8 931 2788)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_8 931 2788 (by decide +kernel))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_7 2171 1647) (Block.part data21_8 0 931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 2171 1647 (by decide +kernel)) (Block.ok.part holds21_8 0 931 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_6 3255 564) (Block.part data21_7 0 2171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 3255 564 (by decide +kernel)) (Block.ok.part holds21_7 0 2171 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.part data21_6 183 3072)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_6 183 3072 (by decide +kernel))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_5 830 2989) (Block.part data21_6 0 183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 830 2989 (by decide +kernel)) (Block.ok.part holds21_6 0 183 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 1412 2407) (Block.part data21_5 0 830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 1412 2407 (by decide +kernel)) (Block.ok.part holds21_5 0 830 (by decide +kernel)))
