module

public import PeakReview.Proofs.Edge16S104.Part00076

/-! Terminal root 16. The kernel checks every transition on 165,918 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds13_12 : Block.ok 16 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_16 3246 747) (Block.add data14_17 (Block.part data14_18 0 832)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 3246 747 (by decide +kernel)) (Block.ok.add holds14_17 (Block.ok.part holds14_18 0 832 (by decide +kernel))))

theorem holds13_11 : Block.ok 16 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_15 1559 2433) (Block.part data14_16 0 3246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_15 1559 2433 (by decide +kernel)) (Block.ok.part holds14_16 0 3246 (by decide +kernel)))

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_14 40 3953) (Block.part data14_15 0 1559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 40 3953 (by decide +kernel)) (Block.ok.part holds14_15 0 1559 (by decide +kernel)))

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_12 2540 1452) (Block.add data14_13 (Block.part data14_14 0 40)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 2540 1452 (by decide +kernel)) (Block.ok.add holds14_13 (Block.ok.part holds14_14 0 40 (by decide +kernel))))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_11 980 3013) (Block.part data14_12 0 2540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 980 3013 (by decide +kernel)) (Block.ok.part holds14_12 0 2540 (by decide +kernel)))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 3452 541) (Block.add data14_10 (Block.part data14_11 0 980)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 3452 541 (by decide +kernel)) (Block.ok.add holds14_10 (Block.ok.part holds14_11 0 980 (by decide +kernel))))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_8 1885 2108) (Block.part data14_9 0 3452))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 1885 2108 (by decide +kernel)) (Block.ok.part holds14_9 0 3452 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_7 349 3643) (Block.part data14_8 0 1885))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 349 3643 (by decide +kernel)) (Block.ok.part holds14_8 0 1885 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 2692 1300) (Block.add data14_6 (Block.part data14_7 0 349)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 2692 1300 (by decide +kernel)) (Block.ok.add holds14_6 (Block.ok.part holds14_7 0 349 (by decide +kernel))))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_4 973 3020) (Block.part data14_5 0 2692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 973 3020 (by decide +kernel)) (Block.ok.part holds14_5 0 2692 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 3349 643) (Block.add data14_3 (Block.part data14_4 0 973)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 3349 643 (by decide +kernel)) (Block.ok.add holds14_3 (Block.ok.part holds14_4 0 973 (by decide +kernel))))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1669 2324) (Block.part data14_2 0 3349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1669 2324 (by decide +kernel)) (Block.ok.part holds14_2 0 3349 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1669 (by decide +kernel)))

theorem holds12_14 : Block.ok 16 data12_14 :=
  Block.pass (b := (Block.add (Block.part data13_16 3727 255) data13_17)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_16 3727 255 (by decide +kernel)) holds13_17)

theorem holds12_13 : Block.ok 16 data12_13 :=
  Block.pass (b := (Block.add (Block.part data13_15 3386 597) (Block.part data13_16 0 3727))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_15 3386 597 (by decide +kernel)) (Block.ok.part holds13_16 0 3727 (by decide +kernel)))

theorem holds12_12 : Block.ok 16 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_14 2943 1039) (Block.part data13_15 0 3386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_14 2943 1039 (by decide +kernel)) (Block.ok.part holds13_15 0 3386 (by decide +kernel)))

theorem holds12_11 : Block.ok 16 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_13 2389 1593) (Block.part data13_14 0 2943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_13 2389 1593 (by decide +kernel)) (Block.ok.part holds13_14 0 2943 (by decide +kernel)))

theorem holds12_10 : Block.ok 16 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_12 1535 2448) (Block.part data13_13 0 2389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_12 1535 2448 (by decide +kernel)) (Block.ok.part holds13_13 0 2389 (by decide +kernel)))

theorem holds12_9 : Block.ok 16 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_11 640 3342) (Block.part data13_12 0 1535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 640 3342 (by decide +kernel)) (Block.ok.part holds13_12 0 1535 (by decide +kernel)))

theorem holds12_8 : Block.ok 16 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_9 3639 343) (Block.add data13_10 (Block.part data13_11 0 640)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 3639 343 (by decide +kernel)) (Block.ok.add holds13_10 (Block.ok.part holds13_11 0 640 (by decide +kernel))))

theorem holds12_7 : Block.ok 16 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_8 2626 1356) (Block.part data13_9 0 3639))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 2626 1356 (by decide +kernel)) (Block.ok.part holds13_9 0 3639 (by decide +kernel)))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_7 1527 2456) (Block.part data13_8 0 2626))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 1527 2456 (by decide +kernel)) (Block.ok.part holds13_8 0 2626 (by decide +kernel)))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_6 486 3496) (Block.part data13_7 0 1527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 486 3496 (by decide +kernel)) (Block.ok.part holds13_7 0 1527 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 3710 272) (Block.add data13_5 (Block.part data13_6 0 486)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 3710 272 (by decide +kernel)) (Block.ok.add holds13_5 (Block.ok.part holds13_6 0 486 (by decide +kernel))))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 2880 1102) (Block.part data13_4 0 3710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 2880 1102 (by decide +kernel)) (Block.ok.part holds13_4 0 3710 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 2019 1964) (Block.part data13_3 0 2880))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 2019 1964 (by decide +kernel)) (Block.ok.part holds13_3 0 2880 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 1091 2891) (Block.part data13_2 0 2019))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 1091 2891 (by decide +kernel)) (Block.ok.part holds13_2 0 2019 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 1091))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 1091 (by decide +kernel)))

theorem holds11_12 : Block.ok 16 data11_12 :=
  Block.pass (b := (Block.add (Block.part data12_13 3573 436) data12_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_13 3573 436 (by decide +kernel)) holds12_14)

theorem holds11_11 : Block.ok 16 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_12 3025 983) (Block.part data12_13 0 3573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_12 3025 983 (by decide +kernel)) (Block.ok.part holds12_13 0 3573 (by decide +kernel)))

theorem holds11_10 : Block.ok 16 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_11 2380 1629) (Block.part data12_12 0 3025))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_11 2380 1629 (by decide +kernel)) (Block.ok.part holds12_12 0 3025 (by decide +kernel)))

theorem holds11_9 : Block.ok 16 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_10 1599 2410) (Block.part data12_11 0 2380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 1599 2410 (by decide +kernel)) (Block.ok.part holds12_11 0 2380 (by decide +kernel)))

theorem holds11_8 : Block.ok 16 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_9 794 3214) (Block.part data12_10 0 1599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 794 3214 (by decide +kernel)) (Block.ok.part holds12_10 0 1599 (by decide +kernel)))

theorem holds11_7 : Block.ok 16 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_8 44 3965) (Block.part data12_9 0 794))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 44 3965 (by decide +kernel)) (Block.ok.part holds12_9 0 794 (by decide +kernel)))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_6 3441 567) (Block.add data12_7 (Block.part data12_8 0 44)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 3441 567 (by decide +kernel)) (Block.ok.add holds12_7 (Block.ok.part holds12_8 0 44 (by decide +kernel))))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 2929 1080) (Block.part data12_6 0 3441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 2929 1080 (by decide +kernel)) (Block.ok.part holds12_6 0 3441 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 2367 1642) (Block.part data12_5 0 2929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 2367 1642 (by decide +kernel)) (Block.ok.part holds12_5 0 2929 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 1929 2079) (Block.part data12_4 0 2367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 1929 2079 (by decide +kernel)) (Block.ok.part holds12_4 0 2367 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 1299 2710) (Block.part data12_3 0 1929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 1299 2710 (by decide +kernel)) (Block.ok.part holds12_3 0 1929 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 655 3354) (Block.part data12_2 0 1299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 655 3354 (by decide +kernel)) (Block.ok.part holds12_2 0 1299 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 655 (by decide +kernel)))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_11 2694 1172) data11_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_11 2694 1172 (by decide +kernel)) holds11_12)
