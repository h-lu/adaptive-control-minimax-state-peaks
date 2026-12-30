module

public import PeakReview.Proofs.Edge16S037.Part00055

/-! Terminal root 16. The kernel checks every transition on 164,040 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S037
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 1241 2678) (Block.part data16_6 0 2646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 1241 2678 (by decide +kernel)) (Block.ok.part holds16_6 0 2646 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 3833 86) (Block.add data16_4 (Block.part data16_5 0 1241)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 3833 86 (by decide +kernel)) (Block.ok.add holds16_4 (Block.ok.part holds16_5 0 1241 (by decide +kernel))))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 2596 1323) (Block.part data16_3 0 3833))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 2596 1323 (by decide +kernel)) (Block.ok.part holds16_3 0 3833 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1340 2579) (Block.part data16_2 0 2596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1340 2579 (by decide +kernel)) (Block.ok.part holds16_2 0 2596 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1340 (by decide +kernel)))

theorem holds14_14 : Block.ok 16 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_17 3329 684) data15_18)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 3329 684 (by decide +kernel)) holds15_18)

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_16 2453 1560) (Block.part data15_17 0 3329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 2453 1560 (by decide +kernel)) (Block.ok.part holds15_17 0 3329 (by decide +kernel)))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_15 1480 2534) (Block.part data15_16 0 2453))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 1480 2534 (by decide +kernel)) (Block.ok.part holds15_16 0 2453 (by decide +kernel)))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_14 511 3502) (Block.part data15_15 0 1480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 511 3502 (by decide +kernel)) (Block.ok.part holds15_15 0 1480 (by decide +kernel)))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_12 3571 442) (Block.add data15_13 (Block.part data15_14 0 511)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 3571 442 (by decide +kernel)) (Block.ok.add holds15_13 (Block.ok.part holds15_14 0 511 (by decide +kernel))))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_11 2501 1513) (Block.part data15_12 0 3571))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 2501 1513 (by decide +kernel)) (Block.ok.part holds15_12 0 3571 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_10 1389 2624) (Block.part data15_11 0 2501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 1389 2624 (by decide +kernel)) (Block.ok.part holds15_11 0 2501 (by decide +kernel)))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_9 286 3727) (Block.part data15_10 0 1389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 286 3727 (by decide +kernel)) (Block.ok.part holds15_10 0 1389 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 3224 790) (Block.add data15_8 (Block.part data15_9 0 286)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 3224 790 (by decide +kernel)) (Block.ok.add holds15_8 (Block.ok.part holds15_9 0 286 (by decide +kernel))))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 2120 1893) (Block.part data15_7 0 3224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 2120 1893 (by decide +kernel)) (Block.ok.part holds15_7 0 3224 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 969 3044) (Block.part data15_6 0 2120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 969 3044 (by decide +kernel)) (Block.ok.part holds15_6 0 2120 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 3738 276) (Block.add data15_4 (Block.part data15_5 0 969)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 3738 276 (by decide +kernel)) (Block.ok.add holds15_4 (Block.ok.part holds15_5 0 969 (by decide +kernel))))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2517 1496) (Block.part data15_3 0 3738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2517 1496 (by decide +kernel)) (Block.ok.part holds15_3 0 3738 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1250 2763) (Block.part data15_2 0 2517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1250 2763 (by decide +kernel)) (Block.ok.part holds15_2 0 2517 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1250 (by decide +kernel)))

theorem holds13_11 : Block.ok 16 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_13 3400 508) data14_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 3400 508 (by decide +kernel)) holds14_14)

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_12 2761 1147) (Block.part data14_13 0 3400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 2761 1147 (by decide +kernel)) (Block.ok.part holds14_13 0 3400 (by decide +kernel)))

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_11 1906 2002) (Block.part data14_12 0 2761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 1906 2002 (by decide +kernel)) (Block.ok.part holds14_12 0 2761 (by decide +kernel)))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_10 971 2937) (Block.part data14_11 0 1906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 971 2937 (by decide +kernel)) (Block.ok.part holds14_11 0 1906 (by decide +kernel)))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_8 3809 99) (Block.add data14_9 (Block.part data14_10 0 971)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 3809 99 (by decide +kernel)) (Block.ok.add holds14_9 (Block.ok.part holds14_10 0 971 (by decide +kernel))))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 2778 1129) (Block.part data14_8 0 3809))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 2778 1129 (by decide +kernel)) (Block.ok.part holds14_8 0 3809 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 1683 2225) (Block.part data14_7 0 2778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 1683 2225 (by decide +kernel)) (Block.ok.part holds14_7 0 2778 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 527 3381) (Block.part data14_6 0 1683))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 527 3381 (by decide +kernel)) (Block.ok.part holds14_6 0 1683 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 3355 553) (Block.add data14_4 (Block.part data14_5 0 527)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 3355 553 (by decide +kernel)) (Block.ok.add holds14_4 (Block.ok.part holds14_5 0 527 (by decide +kernel))))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 2247 1661) (Block.part data14_3 0 3355))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 2247 1661 (by decide +kernel)) (Block.ok.part holds14_3 0 3355 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1069 2839) (Block.part data14_2 0 2247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1069 2839 (by decide +kernel)) (Block.ok.part holds14_2 0 2247 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1069))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1069 (by decide +kernel)))

theorem holds12_11 : Block.ok 16 data12_11 :=
  Block.pass (b := (Block.part data13_11 147 3850)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_11 147 3850 (by decide +kernel))

theorem holds12_10 : Block.ok 16 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_10 295 3702) (Block.part data13_11 0 147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 295 3702 (by decide +kernel)) (Block.ok.part holds13_11 0 147 (by decide +kernel)))

theorem holds12_9 : Block.ok 16 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_9 283 3714) (Block.part data13_10 0 295))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 283 3714 (by decide +kernel)) (Block.ok.part holds13_10 0 295 (by decide +kernel)))

theorem holds12_8 : Block.ok 16 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_8 273 3723) (Block.part data13_9 0 283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 273 3723 (by decide +kernel)) (Block.ok.part holds13_9 0 283 (by decide +kernel)))

theorem holds12_7 : Block.ok 16 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_7 288 3709) (Block.part data13_8 0 273))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 288 3709 (by decide +kernel)) (Block.ok.part holds13_8 0 273 (by decide +kernel)))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_6 314 3683) (Block.part data13_7 0 288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 314 3683 (by decide +kernel)) (Block.ok.part holds13_7 0 288 (by decide +kernel)))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_5 286 3711) (Block.part data13_6 0 314))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 286 3711 (by decide +kernel)) (Block.ok.part holds13_6 0 314 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 170 3826) (Block.part data13_5 0 286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 170 3826 (by decide +kernel)) (Block.ok.part holds13_5 0 286 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 70 3927) (Block.part data13_4 0 170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 70 3927 (by decide +kernel)) (Block.ok.part holds13_4 0 170 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_1 3943 54) (Block.add data13_2 (Block.part data13_3 0 70)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 3943 54 (by decide +kernel)) (Block.ok.add holds13_2 (Block.ok.part holds13_3 0 70 (by decide +kernel))))
