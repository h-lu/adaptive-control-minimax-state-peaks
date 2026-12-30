module

public import PeakReview.Proofs.Edge20S009.Part00055

/-! Terminal root 20. The kernel checks every transition on 163,753 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds13_7 : Block.ok 20 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_8 2554 1383) (Block.part data14_9 0 3526))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 2554 1383 (by decide +kernel)) (Block.ok.part holds14_9 0 3526 (by decide +kernel)))

theorem holds13_6 : Block.ok 20 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 1584 2352) (Block.part data14_8 0 2554))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 1584 2352 (by decide +kernel)) (Block.ok.part holds14_8 0 2554 (by decide +kernel)))

theorem holds13_5 : Block.ok 20 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 580 3357) (Block.part data14_7 0 1584))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 580 3357 (by decide +kernel)) (Block.ok.part holds14_7 0 1584 (by decide +kernel)))

theorem holds13_4 : Block.ok 20 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 3549 388) (Block.add data14_5 (Block.part data14_6 0 580)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 3549 388 (by decide +kernel)) (Block.ok.add holds14_5 (Block.ok.part holds14_6 0 580 (by decide +kernel))))

theorem holds13_3 : Block.ok 20 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 2534 1402) (Block.part data14_4 0 3549))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 2534 1402 (by decide +kernel)) (Block.ok.part holds14_4 0 3549 (by decide +kernel)))

theorem holds13_2 : Block.ok 20 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 1626 2311) (Block.part data14_3 0 2534))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1626 2311 (by decide +kernel)) (Block.ok.part holds14_3 0 2534 (by decide +kernel)))

theorem holds13_1 : Block.ok 20 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 782 3155) (Block.part data14_2 0 1626))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 782 3155 (by decide +kernel)) (Block.ok.part holds14_2 0 1626 (by decide +kernel)))

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 782))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 782 (by decide +kernel)))

theorem holds12_17 : Block.ok 20 data12_17 :=
  Block.pass (b := (Block.add (Block.part data13_21 2732 1151) data13_22)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_21 2732 1151 (by decide +kernel)) holds13_22)

theorem holds12_16 : Block.ok 20 data12_16 :=
  Block.pass (b := (Block.add (Block.part data13_20 1450 2433) (Block.part data13_21 0 2732))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_20 1450 2433 (by decide +kernel)) (Block.ok.part holds13_21 0 2732 (by decide +kernel)))

theorem holds12_15 : Block.ok 20 data12_15 :=
  Block.pass (b := (Block.add (Block.part data13_19 130 3753) (Block.part data13_20 0 1450))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_19 130 3753 (by decide +kernel)) (Block.ok.part holds13_20 0 1450 (by decide +kernel)))

theorem holds12_14 : Block.ok 20 data12_14 :=
  Block.pass (b := (Block.add (Block.part data13_17 2740 1143) (Block.add data13_18 (Block.part data13_19 0 130)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_17 2740 1143 (by decide +kernel)) (Block.ok.add holds13_18 (Block.ok.part holds13_19 0 130 (by decide +kernel))))

theorem holds12_13 : Block.ok 20 data12_13 :=
  Block.pass (b := (Block.add (Block.part data13_16 1408 2475) (Block.part data13_17 0 2740))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_16 1408 2475 (by decide +kernel)) (Block.ok.part holds13_17 0 2740 (by decide +kernel)))

theorem holds12_12 : Block.ok 20 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_15 137 3746) (Block.part data13_16 0 1408))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_15 137 3746 (by decide +kernel)) (Block.ok.part holds13_16 0 1408 (by decide +kernel)))

theorem holds12_11 : Block.ok 20 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_13 2899 984) (Block.add data13_14 (Block.part data13_15 0 137)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_13 2899 984 (by decide +kernel)) (Block.ok.add holds13_14 (Block.ok.part holds13_15 0 137 (by decide +kernel))))

theorem holds12_10 : Block.ok 20 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_12 1626 2257) (Block.part data13_13 0 2899))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_12 1626 2257 (by decide +kernel)) (Block.ok.part holds13_13 0 2899 (by decide +kernel)))

theorem holds12_9 : Block.ok 20 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_11 559 3324) (Block.part data13_12 0 1626))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 559 3324 (by decide +kernel)) (Block.ok.part holds13_12 0 1626 (by decide +kernel)))

theorem holds12_8 : Block.ok 20 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_9 3241 642) (Block.add data13_10 (Block.part data13_11 0 559)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 3241 642 (by decide +kernel)) (Block.ok.add holds13_10 (Block.ok.part holds13_11 0 559 (by decide +kernel))))

theorem holds12_7 : Block.ok 20 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_8 2277 1606) (Block.part data13_9 0 3241))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 2277 1606 (by decide +kernel)) (Block.ok.part holds13_9 0 3241 (by decide +kernel)))

theorem holds12_6 : Block.ok 20 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_7 1488 2395) (Block.part data13_8 0 2277))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 1488 2395 (by decide +kernel)) (Block.ok.part holds13_8 0 2277 (by decide +kernel)))

theorem holds12_5 : Block.ok 20 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_6 692 3191) (Block.part data13_7 0 1488))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 692 3191 (by decide +kernel)) (Block.ok.part holds13_7 0 1488 (by decide +kernel)))

theorem holds12_4 : Block.ok 20 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 3616 267) (Block.add data13_5 (Block.part data13_6 0 692)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 3616 267 (by decide +kernel)) (Block.ok.add holds13_5 (Block.ok.part holds13_6 0 692 (by decide +kernel))))

theorem holds12_3 : Block.ok 20 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 2643 1240) (Block.part data13_4 0 3616))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 2643 1240 (by decide +kernel)) (Block.ok.part holds13_4 0 3616 (by decide +kernel)))

theorem holds12_2 : Block.ok 20 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1689 2194) (Block.part data13_3 0 2643))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1689 2194 (by decide +kernel)) (Block.ok.part holds13_3 0 2643 (by decide +kernel)))

theorem holds12_1 : Block.ok 20 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 840 3043) (Block.part data13_2 0 1689))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 840 3043 (by decide +kernel)) (Block.ok.part holds13_2 0 1689 (by decide +kernel)))

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 840))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 840 (by decide +kernel)))

theorem holds11_14 : Block.ok 20 data11_14 :=
  Block.pass (b := (Block.add (Block.part data12_16 2792 1053) data12_17)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_16 2792 1053 (by decide +kernel)) holds12_17)

theorem holds11_13 : Block.ok 20 data11_13 :=
  Block.pass (b := (Block.add (Block.part data12_15 1684 2161) (Block.part data12_16 0 2792))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_15 1684 2161 (by decide +kernel)) (Block.ok.part holds12_16 0 2792 (by decide +kernel)))

theorem holds11_12 : Block.ok 20 data11_12 :=
  Block.pass (b := (Block.add (Block.part data12_14 557 3287) (Block.part data12_15 0 1684))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_14 557 3287 (by decide +kernel)) (Block.ok.part holds12_15 0 1684 (by decide +kernel)))

theorem holds11_11 : Block.ok 20 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_12 3416 429) (Block.add data12_13 (Block.part data12_14 0 557)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_12 3416 429 (by decide +kernel)) (Block.ok.add holds12_13 (Block.ok.part holds12_14 0 557 (by decide +kernel))))

theorem holds11_10 : Block.ok 20 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_11 2477 1368) (Block.part data12_12 0 3416))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_11 2477 1368 (by decide +kernel)) (Block.ok.part holds12_12 0 3416 (by decide +kernel)))

theorem holds11_9 : Block.ok 20 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_10 1760 2084) (Block.part data12_11 0 2477))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 1760 2084 (by decide +kernel)) (Block.ok.part holds12_11 0 2477 (by decide +kernel)))

theorem holds11_8 : Block.ok 20 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_9 983 2862) (Block.part data12_10 0 1760))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 983 2862 (by decide +kernel)) (Block.ok.part holds12_10 0 1760 (by decide +kernel)))

theorem holds11_7 : Block.ok 20 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_8 169 3676) (Block.part data12_9 0 983))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 169 3676 (by decide +kernel)) (Block.ok.part holds12_9 0 983 (by decide +kernel)))

theorem holds11_6 : Block.ok 20 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_6 3322 523) (Block.add data12_7 (Block.part data12_8 0 169)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 3322 523 (by decide +kernel)) (Block.ok.add holds12_7 (Block.ok.part holds12_8 0 169 (by decide +kernel))))

theorem holds11_5 : Block.ok 20 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 2873 972) (Block.part data12_6 0 3322))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 2873 972 (by decide +kernel)) (Block.ok.part holds12_6 0 3322 (by decide +kernel)))

theorem holds11_4 : Block.ok 20 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 2375 1470) (Block.part data12_5 0 2873))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 2375 1470 (by decide +kernel)) (Block.ok.part holds12_5 0 2873 (by decide +kernel)))

theorem holds11_3 : Block.ok 20 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 1725 2119) (Block.part data12_4 0 2375))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 1725 2119 (by decide +kernel)) (Block.ok.part holds12_4 0 2375 (by decide +kernel)))

theorem holds11_2 : Block.ok 20 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 1033 2812) (Block.part data12_3 0 1725))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 1033 2812 (by decide +kernel)) (Block.ok.part holds12_3 0 1725 (by decide +kernel)))

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 431 3414) (Block.part data12_2 0 1033))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 431 3414 (by decide +kernel)) (Block.ok.part holds12_2 0 1033 (by decide +kernel)))

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 431))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 431 (by decide +kernel)))

theorem holds10_15 : Block.ok 20 data10_15 :=
  Block.pass (b := (Block.part data11_14 468 3512)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_14 468 3512 (by decide +kernel))
