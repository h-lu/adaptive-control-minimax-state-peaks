module

public import PeakReview.Proofs.Edge20S007.Part00055

/-! Terminal root 20. The kernel checks every transition on 162,637 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds11_9 : Block.ok 20 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_9 1601 2296) (Block.part data12_10 0 1318))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 1601 2296 (by decide +kernel)) (Block.ok.part holds12_10 0 1318 (by decide +kernel)))

theorem holds11_8 : Block.ok 20 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_8 1697 2200) (Block.part data12_9 0 1601))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 1697 2200 (by decide +kernel)) (Block.ok.part holds12_9 0 1601 (by decide +kernel)))

theorem holds11_7 : Block.ok 20 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_7 1702 2195) (Block.part data12_8 0 1697))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 1702 2195 (by decide +kernel)) (Block.ok.part holds12_8 0 1697 (by decide +kernel)))

theorem holds11_6 : Block.ok 20 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_6 1698 2199) (Block.part data12_7 0 1702))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 1698 2199 (by decide +kernel)) (Block.ok.part holds12_7 0 1702 (by decide +kernel)))

theorem holds11_5 : Block.ok 20 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 1551 2346) (Block.part data12_6 0 1698))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 1551 2346 (by decide +kernel)) (Block.ok.part holds12_6 0 1698 (by decide +kernel)))

theorem holds11_4 : Block.ok 20 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 1217 2680) (Block.part data12_5 0 1551))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 1217 2680 (by decide +kernel)) (Block.ok.part holds12_5 0 1551 (by decide +kernel)))

theorem holds11_3 : Block.ok 20 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 962 2935) (Block.part data12_4 0 1217))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 962 2935 (by decide +kernel)) (Block.ok.part holds12_4 0 1217 (by decide +kernel)))

theorem holds11_2 : Block.ok 20 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 746 3151) (Block.part data12_3 0 962))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 746 3151 (by decide +kernel)) (Block.ok.part holds12_3 0 962 (by decide +kernel)))

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 429 3468) (Block.part data12_2 0 746))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 429 3468 (by decide +kernel)) (Block.ok.part holds12_2 0 746 (by decide +kernel)))

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 429))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 429 (by decide +kernel)))

theorem holds10_12 : Block.ok 20 data10_12 :=
  Block.pass (b := (Block.part data11_12 275 3583)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_12 275 3583 (by decide +kernel))

theorem holds10_11 : Block.ok 20 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_11 576 3282) (Block.part data11_12 0 275))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_11 576 3282 (by decide +kernel)) (Block.ok.part holds11_12 0 275 (by decide +kernel)))

theorem holds10_10 : Block.ok 20 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_10 786 3072) (Block.part data11_11 0 576))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 786 3072 (by decide +kernel)) (Block.ok.part holds11_11 0 576 (by decide +kernel)))

theorem holds10_9 : Block.ok 20 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_9 791 3067) (Block.part data11_10 0 786))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 791 3067 (by decide +kernel)) (Block.ok.part holds11_10 0 786 (by decide +kernel)))

theorem holds10_8 : Block.ok 20 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_8 516 3341) (Block.part data11_9 0 791))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 516 3341 (by decide +kernel)) (Block.ok.part holds11_9 0 791 (by decide +kernel)))

theorem holds10_7 : Block.ok 20 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_7 353 3505) (Block.part data11_8 0 516))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 353 3505 (by decide +kernel)) (Block.ok.part holds11_8 0 516 (by decide +kernel)))

theorem holds10_6 : Block.ok 20 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_6 147 3711) (Block.part data11_7 0 353))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 147 3711 (by decide +kernel)) (Block.ok.part holds11_7 0 353 (by decide +kernel)))

theorem holds10_5 : Block.ok 20 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_4 3821 36) (Block.add data11_5 (Block.part data11_6 0 147)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 3821 36 (by decide +kernel)) (Block.ok.add holds11_5 (Block.ok.part holds11_6 0 147 (by decide +kernel))))

theorem holds10_4 : Block.ok 20 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_3 3657 201) (Block.part data11_4 0 3821))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 3657 201 (by decide +kernel)) (Block.ok.part holds11_4 0 3821 (by decide +kernel)))

theorem holds10_3 : Block.ok 20 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_2 3699 159) (Block.part data11_3 0 3657))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 3699 159 (by decide +kernel)) (Block.ok.part holds11_3 0 3657 (by decide +kernel)))

theorem holds10_2 : Block.ok 20 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_1 3691 167) (Block.part data11_2 0 3699))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 3691 167 (by decide +kernel)) (Block.ok.part holds11_2 0 3699 (by decide +kernel)))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 3736 121) (Block.part data11_1 0 3691))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 3736 121 (by decide +kernel)) (Block.ok.part holds11_1 0 3691 (by decide +kernel)))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 3736)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 3736 (by decide +kernel))

theorem holds9_12 : Block.ok 20 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_11 3952 25) data10_12)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 3952 25 (by decide +kernel)) holds10_12)

theorem holds9_11 : Block.ok 20 data9_11 :=
  Block.pass (b := (Block.part data10_11 42 3910)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_11 42 3910 (by decide +kernel))

theorem holds9_10 : Block.ok 20 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_9 3892 85) (Block.add data10_10 (Block.part data10_11 0 42)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 3892 85 (by decide +kernel)) (Block.ok.add holds10_10 (Block.ok.part holds10_11 0 42 (by decide +kernel))))

theorem holds9_9 : Block.ok 20 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_8 3812 166) (Block.part data10_9 0 3892))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 3812 166 (by decide +kernel)) (Block.ok.part holds10_9 0 3892 (by decide +kernel)))

theorem holds9_8 : Block.ok 20 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_7 3654 323) (Block.part data10_8 0 3812))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 3654 323 (by decide +kernel)) (Block.ok.part holds10_8 0 3812 (by decide +kernel)))

theorem holds9_7 : Block.ok 20 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_6 3542 436) (Block.part data10_7 0 3654))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 3542 436 (by decide +kernel)) (Block.ok.part holds10_7 0 3654 (by decide +kernel)))

theorem holds9_6 : Block.ok 20 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_5 3363 614) (Block.part data10_6 0 3542))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 3363 614 (by decide +kernel)) (Block.ok.part holds10_6 0 3542 (by decide +kernel)))

theorem holds9_5 : Block.ok 20 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_4 3210 768) (Block.part data10_5 0 3363))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 3210 768 (by decide +kernel)) (Block.ok.part holds10_5 0 3363 (by decide +kernel)))

theorem holds9_4 : Block.ok 20 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_3 3039 938) (Block.part data10_4 0 3210))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3039 938 (by decide +kernel)) (Block.ok.part holds10_4 0 3210 (by decide +kernel)))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_2 3224 754) (Block.part data10_3 0 3039))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 3224 754 (by decide +kernel)) (Block.ok.part holds10_3 0 3039 (by decide +kernel)))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_1 3323 654) (Block.part data10_2 0 3224))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3323 654 (by decide +kernel)) (Block.ok.part holds10_2 0 3224 (by decide +kernel)))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 3532 445) (Block.part data10_1 0 3323))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3532 445 (by decide +kernel)) (Block.ok.part holds10_1 0 3323 (by decide +kernel)))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 3532)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 3532 (by decide +kernel))

theorem holds8_11 : Block.ok 20 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_11 3494 357) data9_12)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 3494 357 (by decide +kernel)) holds9_12)

theorem holds8_10 : Block.ok 20 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_10 3117 734) (Block.part data9_11 0 3494))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 3117 734 (by decide +kernel)) (Block.ok.part holds9_11 0 3494 (by decide +kernel)))

theorem holds8_9 : Block.ok 20 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_9 2596 1255) (Block.part data9_10 0 3117))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 2596 1255 (by decide +kernel)) (Block.ok.part holds9_10 0 3117 (by decide +kernel)))

theorem holds8_8 : Block.ok 20 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_8 2061 1790) (Block.part data9_9 0 2596))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 2061 1790 (by decide +kernel)) (Block.ok.part holds9_9 0 2596 (by decide +kernel)))

theorem holds8_7 : Block.ok 20 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_7 1589 2262) (Block.part data9_8 0 2061))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 1589 2262 (by decide +kernel)) (Block.ok.part holds9_8 0 2061 (by decide +kernel)))

theorem holds8_6 : Block.ok 20 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_6 1144 2707) (Block.part data9_7 0 1589))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 1144 2707 (by decide +kernel)) (Block.ok.part holds9_7 0 1589 (by decide +kernel)))
