module

public import PeakReview.Proofs.Edge16S101S000.Part00006

/-! Terminal root 16. The kernel checks every transition on 162,056 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_10 2803 1079) (Block.part data7_11 0 1998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 2803 1079 (by decide +kernel)) (Block.ok.part holds7_11 0 1998 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_9 3779 103) (Block.part data7_10 0 2803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 3779 103 (by decide +kernel)) (Block.ok.part holds7_10 0 2803 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.part data7_9 867 2912)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_9 867 2912 (by decide +kernel))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_8 1691 2191) (Block.part data7_9 0 867))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 1691 2191 (by decide +kernel)) (Block.ok.part holds7_9 0 867 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_7 2359 1523) (Block.part data7_8 0 1691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 2359 1523 (by decide +kernel)) (Block.ok.part holds7_8 0 1691 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_6 2924 958) (Block.part data7_7 0 2359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2924 958 (by decide +kernel)) (Block.ok.part holds7_7 0 2359 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_5 3420 462) (Block.part data7_6 0 2924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3420 462 (by decide +kernel)) (Block.ok.part holds7_6 0 2924 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.part data7_5 52 3368)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_5 52 3368 (by decide +kernel))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_4 494 3388) (Block.part data7_5 0 52))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 494 3388 (by decide +kernel)) (Block.ok.part holds7_5 0 52 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 1137 2745) (Block.part data7_4 0 494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 1137 2745 (by decide +kernel)) (Block.ok.part holds7_4 0 494 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 1862 2020) (Block.part data7_3 0 1137))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 1862 2020 (by decide +kernel)) (Block.ok.part holds7_3 0 1137 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 2514 1368) (Block.part data7_2 0 1862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2514 1368 (by decide +kernel)) (Block.ok.part holds7_2 0 1862 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3174 708) (Block.part data7_1 0 2514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3174 708 (by decide +kernel)) (Block.ok.part holds7_1 0 2514 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3174)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3174 (by decide +kernel))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_14 3621 185) data6_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 3621 185 (by decide +kernel)) holds6_15)

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_13 3457 350) (Block.part data6_14 0 3621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 3457 350 (by decide +kernel)) (Block.ok.part holds6_14 0 3621 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_12 3357 449) (Block.part data6_13 0 3457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 3357 449 (by decide +kernel)) (Block.ok.part holds6_13 0 3457 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_11 3162 645) (Block.part data6_12 0 3357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 3162 645 (by decide +kernel)) (Block.ok.part holds6_12 0 3357 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_10 2790 1016) (Block.part data6_11 0 3162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 2790 1016 (by decide +kernel)) (Block.ok.part holds6_11 0 3162 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_9 2361 1446) (Block.part data6_10 0 2790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 2361 1446 (by decide +kernel)) (Block.ok.part holds6_10 0 2790 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_8 1886 1920) (Block.part data6_9 0 2361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 1886 1920 (by decide +kernel)) (Block.ok.part holds6_9 0 2361 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_7 1473 2333) (Block.part data6_8 0 1886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 1473 2333 (by decide +kernel)) (Block.ok.part holds6_8 0 1886 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_6 1375 2432) (Block.part data6_7 0 1473))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 1375 2432 (by decide +kernel)) (Block.ok.part holds6_7 0 1473 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_5 1055 2751) (Block.part data6_6 0 1375))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 1055 2751 (by decide +kernel)) (Block.ok.part holds6_6 0 1375 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 812 2995) (Block.part data6_5 0 1055))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 812 2995 (by decide +kernel)) (Block.ok.part holds6_5 0 1055 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 617 3189) (Block.part data6_4 0 812))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 617 3189 (by decide +kernel)) (Block.ok.part holds6_4 0 812 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 367 3440) (Block.part data6_3 0 617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 367 3440 (by decide +kernel)) (Block.ok.part holds6_3 0 617 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 66 3740) (Block.part data6_2 0 367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 66 3740 (by decide +kernel)) (Block.ok.part holds6_2 0 367 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 66))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 66 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_13 3531 341) data5_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 3531 341 (by decide +kernel)) holds5_14)

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_12 3030 842) (Block.part data5_13 0 3531))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 3030 842 (by decide +kernel)) (Block.ok.part holds5_13 0 3531 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_11 2597 1275) (Block.part data5_12 0 3030))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 2597 1275 (by decide +kernel)) (Block.ok.part holds5_12 0 3030 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_10 1807 2064) (Block.part data5_11 0 2597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 1807 2064 (by decide +kernel)) (Block.ok.part holds5_11 0 2597 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_9 937 2935) (Block.part data5_10 0 1807))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 937 2935 (by decide +kernel)) (Block.ok.part holds5_10 0 1807 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_8 90 3782) (Block.part data5_9 0 937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 90 3782 (by decide +kernel)) (Block.ok.part holds5_9 0 937 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_6 3324 548) (Block.add data5_7 (Block.part data5_8 0 90)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 3324 548 (by decide +kernel)) (Block.ok.add holds5_7 (Block.ok.part holds5_8 0 90 (by decide +kernel))))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_5 2822 1049) (Block.part data5_6 0 3324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 2822 1049 (by decide +kernel)) (Block.ok.part holds5_6 0 3324 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 2290 1582) (Block.part data5_5 0 2822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 2290 1582 (by decide +kernel)) (Block.ok.part holds5_5 0 2822 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 1745 2127) (Block.part data5_4 0 2290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1745 2127 (by decide +kernel)) (Block.ok.part holds5_4 0 2290 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 1086 2786) (Block.part data5_3 0 1745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1086 2786 (by decide +kernel)) (Block.ok.part holds5_3 0 1745 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 479 3393) (Block.part data5_2 0 1086))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 479 3393 (by decide +kernel)) (Block.ok.part holds5_2 0 1086 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 479 (by decide +kernel)))
