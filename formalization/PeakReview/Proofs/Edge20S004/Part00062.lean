module

public import PeakReview.Proofs.Edge20S004.Part00055

/-! Terminal root 20. The kernel checks every transition on 165,050 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 107 3814) (Block.part data12_2 0 390))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 107 3814 (by decide +kernel)) (Block.ok.part holds12_2 0 390 (by decide +kernel)))

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 107))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 107 (by decide +kernel)))

theorem holds10_16 : Block.ok 20 data10_16 :=
  Block.pass (b := (Block.part data11_16 4 3923)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_16 4 3923 (by decide +kernel))

theorem holds10_15 : Block.ok 20 data10_15 :=
  Block.pass (b := (Block.add (Block.part data11_14 3905 22) (Block.add data11_15 (Block.part data11_16 0 4)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_14 3905 22 (by decide +kernel)) (Block.ok.add holds11_15 (Block.ok.part holds11_16 0 4 (by decide +kernel))))

theorem holds10_14 : Block.ok 20 data10_14 :=
  Block.pass (b := (Block.add (Block.part data11_13 3761 166) (Block.part data11_14 0 3905))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_13 3761 166 (by decide +kernel)) (Block.ok.part holds11_14 0 3905 (by decide +kernel)))

theorem holds10_13 : Block.ok 20 data10_13 :=
  Block.pass (b := (Block.add (Block.part data11_12 3731 196) (Block.part data11_13 0 3761))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_12 3731 196 (by decide +kernel)) (Block.ok.part holds11_13 0 3761 (by decide +kernel)))

theorem holds10_12 : Block.ok 20 data10_12 :=
  Block.pass (b := (Block.add (Block.part data11_11 3667 260) (Block.part data11_12 0 3731))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_11 3667 260 (by decide +kernel)) (Block.ok.part holds11_12 0 3731 (by decide +kernel)))

theorem holds10_11 : Block.ok 20 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_10 3533 394) (Block.part data11_11 0 3667))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 3533 394 (by decide +kernel)) (Block.ok.part holds11_11 0 3667 (by decide +kernel)))

theorem holds10_10 : Block.ok 20 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_9 3545 382) (Block.part data11_10 0 3533))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 3545 382 (by decide +kernel)) (Block.ok.part holds11_10 0 3533 (by decide +kernel)))

theorem holds10_9 : Block.ok 20 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_8 3491 435) (Block.part data11_9 0 3545))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 3491 435 (by decide +kernel)) (Block.ok.part holds11_9 0 3545 (by decide +kernel)))

theorem holds10_8 : Block.ok 20 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_7 3627 300) (Block.part data11_8 0 3491))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 3627 300 (by decide +kernel)) (Block.ok.part holds11_8 0 3491 (by decide +kernel)))

theorem holds10_7 : Block.ok 20 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_6 3712 215) (Block.part data11_7 0 3627))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 3712 215 (by decide +kernel)) (Block.ok.part holds11_7 0 3627 (by decide +kernel)))

theorem holds10_6 : Block.ok 20 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_5 3877 50) (Block.part data11_6 0 3712))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 3877 50 (by decide +kernel)) (Block.ok.part holds11_6 0 3712 (by decide +kernel)))

theorem holds10_5 : Block.ok 20 data10_5 :=
  Block.pass (b := (Block.part data11_5 117 3760)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_5 117 3760 (by decide +kernel))

theorem holds10_4 : Block.ok 20 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_4 243 3684) (Block.part data11_5 0 117))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 243 3684 (by decide +kernel)) (Block.ok.part holds11_5 0 117 (by decide +kernel)))

theorem holds10_3 : Block.ok 20 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_3 269 3658) (Block.part data11_4 0 243))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 269 3658 (by decide +kernel)) (Block.ok.part holds11_4 0 243 (by decide +kernel)))

theorem holds10_2 : Block.ok 20 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_2 174 3753) (Block.part data11_3 0 269))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 174 3753 (by decide +kernel)) (Block.ok.part holds11_3 0 269 (by decide +kernel)))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_1 23 3904) (Block.part data11_2 0 174))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 23 3904 (by decide +kernel)) (Block.ok.part holds11_2 0 174 (by decide +kernel)))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.add data11_0 (Block.part data11_1 0 23))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds11_0 (Block.ok.part holds11_1 0 23 (by decide +kernel)))

theorem holds9_16 : Block.ok 20 data9_16 :=
  Block.pass (b := (Block.add (Block.part data10_15 4005 2) data10_16)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_15 4005 2 (by decide +kernel)) holds10_16)

theorem holds9_15 : Block.ok 20 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_14 3882 125) (Block.part data10_15 0 4005))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_14 3882 125 (by decide +kernel)) (Block.ok.part holds10_15 0 4005 (by decide +kernel)))

theorem holds9_14 : Block.ok 20 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_13 3698 309) (Block.part data10_14 0 3882))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 3698 309 (by decide +kernel)) (Block.ok.part holds10_14 0 3882 (by decide +kernel)))

theorem holds9_13 : Block.ok 20 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_12 3505 502) (Block.part data10_13 0 3698))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_12 3505 502 (by decide +kernel)) (Block.ok.part holds10_13 0 3698 (by decide +kernel)))

theorem holds9_12 : Block.ok 20 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_11 3469 538) (Block.part data10_12 0 3505))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 3469 538 (by decide +kernel)) (Block.ok.part holds10_12 0 3505 (by decide +kernel)))

theorem holds9_11 : Block.ok 20 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_10 3502 505) (Block.part data10_11 0 3469))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 3502 505 (by decide +kernel)) (Block.ok.part holds10_11 0 3469 (by decide +kernel)))

theorem holds9_10 : Block.ok 20 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_9 3418 589) (Block.part data10_10 0 3502))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 3418 589 (by decide +kernel)) (Block.ok.part holds10_10 0 3502 (by decide +kernel)))

theorem holds9_9 : Block.ok 20 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_8 3376 632) (Block.part data10_9 0 3418))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 3376 632 (by decide +kernel)) (Block.ok.part holds10_9 0 3418 (by decide +kernel)))

theorem holds9_8 : Block.ok 20 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_7 3263 744) (Block.part data10_8 0 3376))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 3263 744 (by decide +kernel)) (Block.ok.part holds10_8 0 3376 (by decide +kernel)))

theorem holds9_7 : Block.ok 20 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_6 3264 743) (Block.part data10_7 0 3263))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 3264 743 (by decide +kernel)) (Block.ok.part holds10_7 0 3263 (by decide +kernel)))

theorem holds9_6 : Block.ok 20 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_5 3242 765) (Block.part data10_6 0 3264))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 3242 765 (by decide +kernel)) (Block.ok.part holds10_6 0 3264 (by decide +kernel)))

theorem holds9_5 : Block.ok 20 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_4 3312 695) (Block.part data10_5 0 3242))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 3312 695 (by decide +kernel)) (Block.ok.part holds10_5 0 3242 (by decide +kernel)))

theorem holds9_4 : Block.ok 20 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_3 3544 463) (Block.part data10_4 0 3312))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3544 463 (by decide +kernel)) (Block.ok.part holds10_4 0 3312 (by decide +kernel)))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_2 3649 358) (Block.part data10_3 0 3544))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 3649 358 (by decide +kernel)) (Block.ok.part holds10_3 0 3544 (by decide +kernel)))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_1 3699 308) (Block.part data10_2 0 3649))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3699 308 (by decide +kernel)) (Block.ok.part holds10_2 0 3649 (by decide +kernel)))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 3777 230) (Block.part data10_1 0 3699))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3777 230 (by decide +kernel)) (Block.ok.part holds10_1 0 3699 (by decide +kernel)))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 3777)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 3777 (by decide +kernel))

theorem holds8_13 : Block.ok 20 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_15 2944 919) data9_16)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 2944 919 (by decide +kernel)) holds9_16)

theorem holds8_12 : Block.ok 20 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_14 2023 1839) (Block.part data9_15 0 2944))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 2023 1839 (by decide +kernel)) (Block.ok.part holds9_15 0 2944 (by decide +kernel)))

theorem holds8_11 : Block.ok 20 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_13 1087 2776) (Block.part data9_14 0 2023))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 1087 2776 (by decide +kernel)) (Block.ok.part holds9_14 0 2023 (by decide +kernel)))

theorem holds8_10 : Block.ok 20 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_12 98 3764) (Block.part data9_13 0 1087))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 98 3764 (by decide +kernel)) (Block.ok.part holds9_13 0 1087 (by decide +kernel)))

theorem holds8_9 : Block.ok 20 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_10 3100 763) (Block.add data9_11 (Block.part data9_12 0 98)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 3100 763 (by decide +kernel)) (Block.ok.add holds9_11 (Block.ok.part holds9_12 0 98 (by decide +kernel))))

theorem holds8_8 : Block.ok 20 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_9 2181 1681) (Block.part data9_10 0 3100))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 2181 1681 (by decide +kernel)) (Block.ok.part holds9_10 0 3100 (by decide +kernel)))
