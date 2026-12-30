module

public import PeakReview.Proofs.Edge16S101S009.Part00013

/-! Terminal root 16. The kernel checks every transition on 167,194 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_7 878 3116) (Block.part data9_8 0 308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 878 3116 (by decide +kernel)) (Block.ok.part holds9_8 0 308 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_6 1364 2629) (Block.part data9_7 0 878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 1364 2629 (by decide +kernel)) (Block.ok.part holds9_7 0 878 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_5 1698 2295) (Block.part data9_6 0 1364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 1698 2295 (by decide +kernel)) (Block.ok.part holds9_6 0 1364 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_4 2061 1932) (Block.part data9_5 0 1698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2061 1932 (by decide +kernel)) (Block.ok.part holds9_5 0 1698 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_3 2455 1539) (Block.part data9_4 0 2061))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2455 1539 (by decide +kernel)) (Block.ok.part holds9_4 0 2061 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_2 2898 1095) (Block.part data9_3 0 2455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2898 1095 (by decide +kernel)) (Block.ok.part holds9_3 0 2455 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 3229 764) (Block.part data9_2 0 2898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 3229 764 (by decide +kernel)) (Block.ok.part holds9_2 0 2898 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 3541 452) (Block.part data9_1 0 3229))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 3541 452 (by decide +kernel)) (Block.ok.part holds9_1 0 3229 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 3541)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 3541 (by decide +kernel))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.part data8_24 514 3507)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_24 514 3507 (by decide +kernel))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_23 622 3399) (Block.part data8_24 0 514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_23 622 3399 (by decide +kernel)) (Block.ok.part holds8_24 0 514 (by decide +kernel)))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_22 710 3310) (Block.part data8_23 0 622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_22 710 3310 (by decide +kernel)) (Block.ok.part holds8_23 0 622 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_21 683 3338) (Block.part data8_22 0 710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_21 683 3338 (by decide +kernel)) (Block.ok.part holds8_22 0 710 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_20 569 3451) (Block.part data8_21 0 683))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 569 3451 (by decide +kernel)) (Block.ok.part holds8_21 0 683 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_19 480 3541) (Block.part data8_20 0 569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 480 3541 (by decide +kernel)) (Block.ok.part holds8_20 0 569 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_18 581 3439) (Block.part data8_19 0 480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 581 3439 (by decide +kernel)) (Block.ok.part holds8_19 0 480 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_17 713 3308) (Block.part data8_18 0 581))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 713 3308 (by decide +kernel)) (Block.ok.part holds8_18 0 581 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_16 891 3129) (Block.part data8_17 0 713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 891 3129 (by decide +kernel)) (Block.ok.part holds8_17 0 713 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_15 1038 2983) (Block.part data8_16 0 891))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 1038 2983 (by decide +kernel)) (Block.ok.part holds8_16 0 891 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_14 1014 3006) (Block.part data8_15 0 1038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 1014 3006 (by decide +kernel)) (Block.ok.part holds8_15 0 1038 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_13 881 3140) (Block.part data8_14 0 1014))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 881 3140 (by decide +kernel)) (Block.ok.part holds8_14 0 1014 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_12 753 3267) (Block.part data8_13 0 881))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 753 3267 (by decide +kernel)) (Block.ok.part holds8_13 0 881 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_11 676 3345) (Block.part data8_12 0 753))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 676 3345 (by decide +kernel)) (Block.ok.part holds8_12 0 753 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_10 677 3343) (Block.part data8_11 0 676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 677 3343 (by decide +kernel)) (Block.ok.part holds8_11 0 676 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_9 739 3282) (Block.part data8_10 0 677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 739 3282 (by decide +kernel)) (Block.ok.part holds8_10 0 677 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_8 781 3239) (Block.part data8_9 0 739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 781 3239 (by decide +kernel)) (Block.ok.part holds8_9 0 739 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_7 952 3069) (Block.part data8_8 0 781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 952 3069 (by decide +kernel)) (Block.ok.part holds8_8 0 781 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_6 1018 3002) (Block.part data8_7 0 952))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 1018 3002 (by decide +kernel)) (Block.ok.part holds8_7 0 952 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_5 954 3067) (Block.part data8_6 0 1018))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 954 3067 (by decide +kernel)) (Block.ok.part holds8_6 0 1018 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_4 832 3188) (Block.part data8_5 0 954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 832 3188 (by decide +kernel)) (Block.ok.part holds8_5 0 954 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_3 616 3405) (Block.part data8_4 0 832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 616 3405 (by decide +kernel)) (Block.ok.part holds8_4 0 832 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_2 427 3593) (Block.part data8_3 0 616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 427 3593 (by decide +kernel)) (Block.ok.part holds8_3 0 616 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 232 3789) (Block.part data8_2 0 427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 232 3789 (by decide +kernel)) (Block.ok.part holds8_2 0 427 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 232))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 232 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.part data7_24 61 3907)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_24 61 3907 (by decide +kernel))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_22 3884 84) (Block.add data7_23 (Block.part data7_24 0 61)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 3884 84 (by decide +kernel)) (Block.ok.add holds7_23 (Block.ok.part holds7_24 0 61 (by decide +kernel))))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_21 3632 335) (Block.part data7_22 0 3884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 3632 335 (by decide +kernel)) (Block.ok.part holds7_22 0 3884 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_20 3285 682) (Block.part data7_21 0 3632))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 3285 682 (by decide +kernel)) (Block.ok.part holds7_21 0 3632 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_19 2822 1146) (Block.part data7_20 0 3285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 2822 1146 (by decide +kernel)) (Block.ok.part holds7_20 0 3285 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_18 2381 1586) (Block.part data7_19 0 2822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 2381 1586 (by decide +kernel)) (Block.ok.part holds7_19 0 2822 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_17 2089 1879) (Block.part data7_18 0 2381))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 2089 1879 (by decide +kernel)) (Block.ok.part holds7_18 0 2381 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_16 1920 2047) (Block.part data7_17 0 2089))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 1920 2047 (by decide +kernel)) (Block.ok.part holds7_17 0 2089 (by decide +kernel)))
