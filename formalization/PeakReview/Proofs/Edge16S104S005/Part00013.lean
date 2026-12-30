module

public import PeakReview.Proofs.Edge16S104S005.Part00006

/-! Terminal root 16. The kernel checks every transition on 167,087 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_6 3512 415) (Block.part data8_7 0 2650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 3512 415 (by decide +kernel)) (Block.ok.part holds8_7 0 2650 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.part data8_6 473 3039)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_6 473 3039 (by decide +kernel))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_5 1381 2546) (Block.part data8_6 0 473))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 1381 2546 (by decide +kernel)) (Block.ok.part holds8_6 0 473 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_4 1938 1988) (Block.part data8_5 0 1381))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 1938 1988 (by decide +kernel)) (Block.ok.part holds8_5 0 1381 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_3 2788 1139) (Block.part data8_4 0 1938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 2788 1139 (by decide +kernel)) (Block.ok.part holds8_4 0 1938 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_2 3560 367) (Block.part data8_3 0 2788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 3560 367 (by decide +kernel)) (Block.ok.part holds8_3 0 2788 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.part data8_2 534 3026)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 534 3026 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 1569 2358) (Block.part data8_2 0 534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1569 2358 (by decide +kernel)) (Block.ok.part holds8_2 0 534 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 2730 1196) (Block.part data8_1 0 1569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2730 1196 (by decide +kernel)) (Block.ok.part holds8_1 0 1569 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 2730)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 2730 (by decide +kernel))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.part data7_20 597 3326)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_20 597 3326 (by decide +kernel))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_19 1155 2768) (Block.part data7_20 0 597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 1155 2768 (by decide +kernel)) (Block.ok.part holds7_20 0 597 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_18 1686 2237) (Block.part data7_19 0 1155))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 1686 2237 (by decide +kernel)) (Block.ok.part holds7_19 0 1155 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_17 2133 1790) (Block.part data7_18 0 1686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 2133 1790 (by decide +kernel)) (Block.ok.part holds7_18 0 1686 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_16 2674 1248) (Block.part data7_17 0 2133))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 2674 1248 (by decide +kernel)) (Block.ok.part holds7_17 0 2133 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_15 3354 569) (Block.part data7_16 0 2674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 3354 569 (by decide +kernel)) (Block.ok.part holds7_16 0 2674 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.part data7_15 6 3348)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_15 6 3348 (by decide +kernel))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_14 298 3625) (Block.part data7_15 0 6))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 298 3625 (by decide +kernel)) (Block.ok.part holds7_15 0 6 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_13 674 3249) (Block.part data7_14 0 298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 674 3249 (by decide +kernel)) (Block.ok.part holds7_14 0 298 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_12 1057 2865) (Block.part data7_13 0 674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 1057 2865 (by decide +kernel)) (Block.ok.part holds7_13 0 674 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_11 1385 2538) (Block.part data7_12 0 1057))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 1385 2538 (by decide +kernel)) (Block.ok.part holds7_12 0 1057 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_10 1709 2214) (Block.part data7_11 0 1385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 1709 2214 (by decide +kernel)) (Block.ok.part holds7_11 0 1385 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_9 2055 1868) (Block.part data7_10 0 1709))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 2055 1868 (by decide +kernel)) (Block.ok.part holds7_10 0 1709 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_8 2511 1411) (Block.part data7_9 0 2055))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2511 1411 (by decide +kernel)) (Block.ok.part holds7_9 0 2055 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_7 2883 1040) (Block.part data7_8 0 2511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 2883 1040 (by decide +kernel)) (Block.ok.part holds7_8 0 2511 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_6 3325 598) (Block.part data7_7 0 2883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 3325 598 (by decide +kernel)) (Block.ok.part holds7_7 0 2883 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_5 3824 99) (Block.part data7_6 0 3325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3824 99 (by decide +kernel)) (Block.ok.part holds7_6 0 3325 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.part data7_5 240 3584)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_5 240 3584 (by decide +kernel))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_4 731 3191) (Block.part data7_5 0 240))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 731 3191 (by decide +kernel)) (Block.ok.part holds7_5 0 240 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 1196 2727) (Block.part data7_4 0 731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 1196 2727 (by decide +kernel)) (Block.ok.part holds7_4 0 731 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 1722 2201) (Block.part data7_3 0 1196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 1722 2201 (by decide +kernel)) (Block.ok.part holds7_3 0 1196 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 2314 1609) (Block.part data7_2 0 1722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2314 1609 (by decide +kernel)) (Block.ok.part holds7_2 0 1722 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3078 844) (Block.part data7_1 0 2314))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3078 844 (by decide +kernel)) (Block.ok.part holds7_1 0 2314 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3078)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3078 (by decide +kernel))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_22 3750 237) data6_23)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 3750 237 (by decide +kernel)) holds6_23)

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_21 3596 392) (Block.part data6_22 0 3750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 3596 392 (by decide +kernel)) (Block.ok.part holds6_22 0 3750 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_20 3513 474) (Block.part data6_21 0 3596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 3513 474 (by decide +kernel)) (Block.ok.part holds6_21 0 3596 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_19 3291 697) (Block.part data6_20 0 3513))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 3291 697 (by decide +kernel)) (Block.ok.part holds6_20 0 3513 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_18 3150 837) (Block.part data6_19 0 3291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 3150 837 (by decide +kernel)) (Block.ok.part holds6_19 0 3291 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_17 3139 848) (Block.part data6_18 0 3150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 3139 848 (by decide +kernel)) (Block.ok.part holds6_18 0 3150 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_16 3081 907) (Block.part data6_17 0 3139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 3081 907 (by decide +kernel)) (Block.ok.part holds6_17 0 3139 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_15 2801 1186) (Block.part data6_16 0 3081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 2801 1186 (by decide +kernel)) (Block.ok.part holds6_16 0 3081 (by decide +kernel)))
