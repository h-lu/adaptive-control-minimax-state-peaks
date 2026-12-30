module

public import PeakReview.Proofs.Edge16S110S011.Part00020

/-! Terminal root 16. The kernel checks every transition on 166,238 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_26 : Block.ok 16 data7_26 :=
  Block.pass (b := (Block.add (Block.part data8_24 3939 89) (Block.part data8_25 0 3671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_24 3939 89 (by decide +kernel)) (Block.ok.part holds8_25 0 3671 (by decide +kernel)))

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.part data8_24 176 3763)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_24 176 3763 (by decide +kernel))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_23 239 3790) (Block.part data8_24 0 176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_23 239 3790 (by decide +kernel)) (Block.ok.part holds8_24 0 176 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_22 385 3644) (Block.part data8_23 0 239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_22 385 3644 (by decide +kernel)) (Block.ok.part holds8_23 0 239 (by decide +kernel)))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_21 581 3447) (Block.part data8_22 0 385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_21 581 3447 (by decide +kernel)) (Block.ok.part holds8_22 0 385 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_20 650 3379) (Block.part data8_21 0 581))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 650 3379 (by decide +kernel)) (Block.ok.part holds8_21 0 581 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_19 609 3419) (Block.part data8_20 0 650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 609 3419 (by decide +kernel)) (Block.ok.part holds8_20 0 650 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_18 679 3350) (Block.part data8_19 0 609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 679 3350 (by decide +kernel)) (Block.ok.part holds8_19 0 609 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_17 693 3336) (Block.part data8_18 0 679))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 693 3336 (by decide +kernel)) (Block.ok.part holds8_18 0 679 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_16 635 3393) (Block.part data8_17 0 693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 635 3393 (by decide +kernel)) (Block.ok.part holds8_17 0 693 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_15 584 3445) (Block.part data8_16 0 635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 584 3445 (by decide +kernel)) (Block.ok.part holds8_16 0 635 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_14 578 3451) (Block.part data8_15 0 584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 578 3451 (by decide +kernel)) (Block.ok.part holds8_15 0 584 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_13 776 3252) (Block.part data8_14 0 578))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 776 3252 (by decide +kernel)) (Block.ok.part holds8_14 0 578 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_12 842 3187) (Block.part data8_13 0 776))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 842 3187 (by decide +kernel)) (Block.ok.part holds8_13 0 776 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_11 870 3159) (Block.part data8_12 0 842))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 870 3159 (by decide +kernel)) (Block.ok.part holds8_12 0 842 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_10 938 3090) (Block.part data8_11 0 870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 938 3090 (by decide +kernel)) (Block.ok.part holds8_11 0 870 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_9 1206 2823) (Block.part data8_10 0 938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 1206 2823 (by decide +kernel)) (Block.ok.part holds8_10 0 938 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_8 1468 2560) (Block.part data8_9 0 1206))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 1468 2560 (by decide +kernel)) (Block.ok.part holds8_9 0 1206 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_7 1688 2341) (Block.part data8_8 0 1468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 1688 2341 (by decide +kernel)) (Block.ok.part holds8_8 0 1468 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_6 1939 2090) (Block.part data8_7 0 1688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 1939 2090 (by decide +kernel)) (Block.ok.part holds8_7 0 1688 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_5 2170 1858) (Block.part data8_6 0 1939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 2170 1858 (by decide +kernel)) (Block.ok.part holds8_6 0 1939 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_4 2332 1697) (Block.part data8_5 0 2170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 2332 1697 (by decide +kernel)) (Block.ok.part holds8_5 0 2170 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_3 2575 1454) (Block.part data8_4 0 2332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 2575 1454 (by decide +kernel)) (Block.ok.part holds8_4 0 2332 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 2695 1333) (Block.part data8_3 0 2575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2695 1333 (by decide +kernel)) (Block.ok.part holds8_3 0 2575 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 2941 1088) (Block.part data8_2 0 2695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2941 1088 (by decide +kernel)) (Block.ok.part holds8_2 0 2695 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3451 577) (Block.part data8_1 0 2941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3451 577 (by decide +kernel)) (Block.ok.part holds8_1 0 2941 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3451)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3451 (by decide +kernel))

theorem holds6_36 : Block.ok 16 data6_36 :=
  Block.pass (b := (Block.add (Block.part data7_40 3457 516) data7_41)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_40 3457 516 (by decide +kernel)) holds7_41)

theorem holds6_35 : Block.ok 16 data6_35 :=
  Block.pass (b := (Block.add (Block.part data7_39 2801 1172) (Block.part data7_40 0 3457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_39 2801 1172 (by decide +kernel)) (Block.ok.part holds7_40 0 3457 (by decide +kernel)))

theorem holds6_34 : Block.ok 16 data6_34 :=
  Block.pass (b := (Block.add (Block.part data7_38 2140 1833) (Block.part data7_39 0 2801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_38 2140 1833 (by decide +kernel)) (Block.ok.part holds7_39 0 2801 (by decide +kernel)))

theorem holds6_33 : Block.ok 16 data6_33 :=
  Block.pass (b := (Block.add (Block.part data7_37 1570 2403) (Block.part data7_38 0 2140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_37 1570 2403 (by decide +kernel)) (Block.ok.part holds7_38 0 2140 (by decide +kernel)))

theorem holds6_32 : Block.ok 16 data6_32 :=
  Block.pass (b := (Block.add (Block.part data7_36 1103 2870) (Block.part data7_37 0 1570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_36 1103 2870 (by decide +kernel)) (Block.ok.part holds7_37 0 1570 (by decide +kernel)))

theorem holds6_31 : Block.ok 16 data6_31 :=
  Block.pass (b := (Block.add (Block.part data7_35 406 3568) (Block.part data7_36 0 1103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_35 406 3568 (by decide +kernel)) (Block.ok.part holds7_36 0 1103 (by decide +kernel)))

theorem holds6_30 : Block.ok 16 data6_30 :=
  Block.pass (b := (Block.add (Block.part data7_33 3604 369) (Block.add data7_34 (Block.part data7_35 0 406)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_33 3604 369 (by decide +kernel)) (Block.ok.add holds7_34 (Block.ok.part holds7_35 0 406 (by decide +kernel))))

theorem holds6_29 : Block.ok 16 data6_29 :=
  Block.pass (b := (Block.add (Block.part data7_32 2930 1043) (Block.part data7_33 0 3604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_32 2930 1043 (by decide +kernel)) (Block.ok.part holds7_33 0 3604 (by decide +kernel)))

theorem holds6_28 : Block.ok 16 data6_28 :=
  Block.pass (b := (Block.add (Block.part data7_31 2285 1688) (Block.part data7_32 0 2930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_31 2285 1688 (by decide +kernel)) (Block.ok.part holds7_32 0 2930 (by decide +kernel)))

theorem holds6_27 : Block.ok 16 data6_27 :=
  Block.pass (b := (Block.add (Block.part data7_30 1531 2442) (Block.part data7_31 0 2285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_30 1531 2442 (by decide +kernel)) (Block.ok.part holds7_31 0 2285 (by decide +kernel)))

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.add (Block.part data7_29 950 3024) (Block.part data7_30 0 1531))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_29 950 3024 (by decide +kernel)) (Block.ok.part holds7_30 0 1531 (by decide +kernel)))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_28 394 3579) (Block.part data7_29 0 950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_28 394 3579 (by decide +kernel)) (Block.ok.part holds7_29 0 950 (by decide +kernel)))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_26 3889 84) (Block.add data7_27 (Block.part data7_28 0 394)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_26 3889 84 (by decide +kernel)) (Block.ok.add holds7_27 (Block.ok.part holds7_28 0 394 (by decide +kernel))))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_25 3388 585) (Block.part data7_26 0 3889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_25 3388 585 (by decide +kernel)) (Block.ok.part holds7_26 0 3889 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_24 2950 1023) (Block.part data7_25 0 3388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_24 2950 1023 (by decide +kernel)) (Block.ok.part holds7_25 0 3388 (by decide +kernel)))
