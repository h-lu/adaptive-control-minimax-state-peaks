module

public import PeakReview.Proofs.Edge16S104S009.Part00020

/-! Terminal root 16. The kernel checks every transition on 165,435 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 1921 2028) (Block.part data6_5 0 2402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 1921 2028 (by decide +kernel)) (Block.ok.part holds6_5 0 2402 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 1527 2422) (Block.part data6_4 0 1921))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 1527 2422 (by decide +kernel)) (Block.ok.part holds6_4 0 1921 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 1034 2915) (Block.part data6_3 0 1527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1034 2915 (by decide +kernel)) (Block.ok.part holds6_3 0 1527 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 626 3323) (Block.part data6_2 0 1034))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 626 3323 (by decide +kernel)) (Block.ok.part holds6_2 0 1034 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 626))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 626 (by decide +kernel)))

theorem holds4_20 : Block.ok 16 data4_20 :=
  Block.pass (b := (Block.add (Block.part data5_22 3244 781) data5_23)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_22 3244 781 (by decide +kernel)) holds5_23)

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_21 2528 1497) (Block.part data5_22 0 3244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 2528 1497 (by decide +kernel)) (Block.ok.part holds5_22 0 3244 (by decide +kernel)))

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_20 1927 2099) (Block.part data5_21 0 2528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_20 1927 2099 (by decide +kernel)) (Block.ok.part holds5_21 0 2528 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_19 1253 2772) (Block.part data5_20 0 1927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 1253 2772 (by decide +kernel)) (Block.ok.part holds5_20 0 1927 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_18 748 3277) (Block.part data5_19 0 1253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 748 3277 (by decide +kernel)) (Block.ok.part holds5_19 0 1253 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_17 357 3669) (Block.part data5_18 0 748))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 357 3669 (by decide +kernel)) (Block.ok.part holds5_18 0 748 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_15 3957 68) (Block.add data5_16 (Block.part data5_17 0 357)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 3957 68 (by decide +kernel)) (Block.ok.add holds5_16 (Block.ok.part holds5_17 0 357 (by decide +kernel))))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_14 3476 550) (Block.part data5_15 0 3957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 3476 550 (by decide +kernel)) (Block.ok.part holds5_15 0 3957 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_13 2962 1063) (Block.part data5_14 0 3476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 2962 1063 (by decide +kernel)) (Block.ok.part holds5_14 0 3476 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_12 2359 1666) (Block.part data5_13 0 2962))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 2359 1666 (by decide +kernel)) (Block.ok.part holds5_13 0 2962 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_11 1761 2265) (Block.part data5_12 0 2359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 1761 2265 (by decide +kernel)) (Block.ok.part holds5_12 0 2359 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_10 1297 2728) (Block.part data5_11 0 1761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 1297 2728 (by decide +kernel)) (Block.ok.part holds5_11 0 1761 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_9 656 3369) (Block.part data5_10 0 1297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 656 3369 (by decide +kernel)) (Block.ok.part holds5_10 0 1297 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_7 3999 26) (Block.add data5_8 (Block.part data5_9 0 656)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 3999 26 (by decide +kernel)) (Block.ok.add holds5_8 (Block.ok.part holds5_9 0 656 (by decide +kernel))))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_6 3281 744) (Block.part data5_7 0 3999))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 3281 744 (by decide +kernel)) (Block.ok.part holds5_7 0 3999 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_5 2630 1396) (Block.part data5_6 0 3281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 2630 1396 (by decide +kernel)) (Block.ok.part holds5_6 0 3281 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 2082 1943) (Block.part data5_5 0 2630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 2082 1943 (by decide +kernel)) (Block.ok.part holds5_5 0 2630 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 1676 2349) (Block.part data5_4 0 2082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1676 2349 (by decide +kernel)) (Block.ok.part holds5_4 0 2082 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 1196 2830) (Block.part data5_3 0 1676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1196 2830 (by decide +kernel)) (Block.ok.part holds5_3 0 1676 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 650 3375) (Block.part data5_2 0 1196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 650 3375 (by decide +kernel)) (Block.ok.part holds5_2 0 1196 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 650 (by decide +kernel)))

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_19 2800 1080) data4_20)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_19 2800 1080 (by decide +kernel)) holds4_20)

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_18 1799 2081) (Block.part data4_19 0 2800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_18 1799 2081 (by decide +kernel)) (Block.ok.part holds4_19 0 2800 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_17 1104 2776) (Block.part data4_18 0 1799))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_17 1104 2776 (by decide +kernel)) (Block.ok.part holds4_18 0 1799 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_16 257 3623) (Block.part data4_17 0 1104))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 257 3623 (by decide +kernel)) (Block.ok.part holds4_17 0 1104 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_14 3206 674) (Block.add data4_15 (Block.part data4_16 0 257)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 3206 674 (by decide +kernel)) (Block.ok.add holds4_15 (Block.ok.part holds4_16 0 257 (by decide +kernel))))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_13 2271 1610) (Block.part data4_14 0 3206))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 2271 1610 (by decide +kernel)) (Block.ok.part holds4_14 0 3206 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_12 1424 2456) (Block.part data4_13 0 2271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 1424 2456 (by decide +kernel)) (Block.ok.part holds4_13 0 2271 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_11 484 3396) (Block.part data4_12 0 1424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 484 3396 (by decide +kernel)) (Block.ok.part holds4_12 0 1424 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_9 3409 471) (Block.add data4_10 (Block.part data4_11 0 484)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 3409 471 (by decide +kernel)) (Block.ok.add holds4_10 (Block.ok.part holds4_11 0 484 (by decide +kernel))))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_8 2508 1372) (Block.part data4_9 0 3409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 2508 1372 (by decide +kernel)) (Block.ok.part holds4_9 0 3409 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_7 1465 2415) (Block.part data4_8 0 2508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 1465 2415 (by decide +kernel)) (Block.ok.part holds4_8 0 2508 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_6 469 3412) (Block.part data4_7 0 1465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 469 3412 (by decide +kernel)) (Block.ok.part holds4_7 0 1465 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 3363 517) (Block.add data4_5 (Block.part data4_6 0 469)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 3363 517 (by decide +kernel)) (Block.ok.add holds4_5 (Block.ok.part holds4_6 0 469 (by decide +kernel))))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 2402 1478) (Block.part data4_4 0 3363))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2402 1478 (by decide +kernel)) (Block.ok.part holds4_4 0 3363 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 1597 2283) (Block.part data4_3 0 2402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1597 2283 (by decide +kernel)) (Block.ok.part holds4_3 0 2402 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 850 3030) (Block.part data4_2 0 1597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 850 3030 (by decide +kernel)) (Block.ok.part holds4_2 0 1597 (by decide +kernel)))
