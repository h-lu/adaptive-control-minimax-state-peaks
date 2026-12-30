module

public import PeakReview.Proofs.Press8.Part00205

/-! Terminal root 8. The kernel checks every transition on 146,537 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds34_17 : Block.ok 8 data34_17 :=
  Block.pass (b := (Block.add (Block.part data35_19 3326 743) (Block.add data35_20 (Block.part data35_21 0 10)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_19 3326 743 (by decide +kernel)) (Block.ok.add holds35_20 (Block.ok.part holds35_21 0 10 (by decide +kernel))))

theorem holds34_16 : Block.ok 8 data34_16 :=
  Block.pass (b := (Block.add (Block.part data35_18 2595 1474) (Block.part data35_19 0 3326))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_18 2595 1474 (by decide +kernel)) (Block.ok.part holds35_19 0 3326 (by decide +kernel)))

theorem holds34_15 : Block.ok 8 data34_15 :=
  Block.pass (b := (Block.add (Block.part data35_17 1900 2169) (Block.part data35_18 0 2595))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_17 1900 2169 (by decide +kernel)) (Block.ok.part holds35_18 0 2595 (by decide +kernel)))

theorem holds34_14 : Block.ok 8 data34_14 :=
  Block.pass (b := (Block.add (Block.part data35_16 1222 2847) (Block.part data35_17 0 1900))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_16 1222 2847 (by decide +kernel)) (Block.ok.part holds35_17 0 1900 (by decide +kernel)))

theorem holds34_13 : Block.ok 8 data34_13 :=
  Block.pass (b := (Block.add (Block.part data35_15 505 3564) (Block.part data35_16 0 1222))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_15 505 3564 (by decide +kernel)) (Block.ok.part holds35_16 0 1222 (by decide +kernel)))

theorem holds34_12 : Block.ok 8 data34_12 :=
  Block.pass (b := (Block.add (Block.part data35_13 3836 233) (Block.add data35_14 (Block.part data35_15 0 505)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_13 3836 233 (by decide +kernel)) (Block.ok.add holds35_14 (Block.ok.part holds35_15 0 505 (by decide +kernel))))

theorem holds34_11 : Block.ok 8 data34_11 :=
  Block.pass (b := (Block.add (Block.part data35_12 3136 933) (Block.part data35_13 0 3836))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_12 3136 933 (by decide +kernel)) (Block.ok.part holds35_13 0 3836 (by decide +kernel)))

theorem holds34_10 : Block.ok 8 data34_10 :=
  Block.pass (b := (Block.add (Block.part data35_11 2548 1521) (Block.part data35_12 0 3136))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_11 2548 1521 (by decide +kernel)) (Block.ok.part holds35_12 0 3136 (by decide +kernel)))

theorem holds34_9 : Block.ok 8 data34_9 :=
  Block.pass (b := (Block.add (Block.part data35_10 1936 2133) (Block.part data35_11 0 2548))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_10 1936 2133 (by decide +kernel)) (Block.ok.part holds35_11 0 2548 (by decide +kernel)))

theorem holds34_8 : Block.ok 8 data34_8 :=
  Block.pass (b := (Block.add (Block.part data35_9 1420 2649) (Block.part data35_10 0 1936))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_9 1420 2649 (by decide +kernel)) (Block.ok.part holds35_10 0 1936 (by decide +kernel)))

theorem holds34_7 : Block.ok 8 data34_7 :=
  Block.pass (b := (Block.add (Block.part data35_8 821 3248) (Block.part data35_9 0 1420))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_8 821 3248 (by decide +kernel)) (Block.ok.part holds35_9 0 1420 (by decide +kernel)))

theorem holds34_6 : Block.ok 8 data34_6 :=
  Block.pass (b := (Block.add (Block.part data35_7 246 3823) (Block.part data35_8 0 821))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_7 246 3823 (by decide +kernel)) (Block.ok.part holds35_8 0 821 (by decide +kernel)))

theorem holds34_5 : Block.ok 8 data34_5 :=
  Block.pass (b := (Block.add (Block.part data35_5 3636 433) (Block.add data35_6 (Block.part data35_7 0 246)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_5 3636 433 (by decide +kernel)) (Block.ok.add holds35_6 (Block.ok.part holds35_7 0 246 (by decide +kernel))))

theorem holds34_4 : Block.ok 8 data34_4 :=
  Block.pass (b := (Block.add (Block.part data35_4 2954 1115) (Block.part data35_5 0 3636))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_4 2954 1115 (by decide +kernel)) (Block.ok.part holds35_5 0 3636 (by decide +kernel)))

theorem holds34_3 : Block.ok 8 data34_3 :=
  Block.pass (b := (Block.add (Block.part data35_3 2188 1881) (Block.part data35_4 0 2954))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_3 2188 1881 (by decide +kernel)) (Block.ok.part holds35_4 0 2954 (by decide +kernel)))

theorem holds34_2 : Block.ok 8 data34_2 :=
  Block.pass (b := (Block.add (Block.part data35_2 1435 2634) (Block.part data35_3 0 2188))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_2 1435 2634 (by decide +kernel)) (Block.ok.part holds35_3 0 2188 (by decide +kernel)))

theorem holds34_1 : Block.ok 8 data34_1 :=
  Block.pass (b := (Block.add (Block.part data35_1 615 3454) (Block.part data35_2 0 1435))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_1 615 3454 (by decide +kernel)) (Block.ok.part holds35_2 0 1435 (by decide +kernel)))

theorem holds34_0 : Block.ok 8 data34_0 :=
  Block.pass (b := (Block.add data35_0 (Block.part data35_1 0 615))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add holds35_0 (Block.ok.part holds35_1 0 615 (by decide +kernel)))

theorem holds33_84 : Block.ok 8 data33_84 :=
  Block.pass (b := (Block.add (Block.part data34_97 3788 275) data34_98)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_97 3788 275 (by decide +kernel)) holds34_98)

theorem holds33_83 : Block.ok 8 data33_83 :=
  Block.pass (b := (Block.add (Block.part data34_96 3374 689) (Block.part data34_97 0 3788))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_96 3374 689 (by decide +kernel)) (Block.ok.part holds34_97 0 3788 (by decide +kernel)))

theorem holds33_82 : Block.ok 8 data33_82 :=
  Block.pass (b := (Block.add (Block.part data34_95 2792 1271) (Block.part data34_96 0 3374))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_95 2792 1271 (by decide +kernel)) (Block.ok.part holds34_96 0 3374 (by decide +kernel)))

theorem holds33_81 : Block.ok 8 data33_81 :=
  Block.pass (b := (Block.add (Block.part data34_94 2145 1918) (Block.part data34_95 0 2792))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_94 2145 1918 (by decide +kernel)) (Block.ok.part holds34_95 0 2792 (by decide +kernel)))

theorem holds33_80 : Block.ok 8 data33_80 :=
  Block.pass (b := (Block.add (Block.part data34_93 1428 2635) (Block.part data34_94 0 2145))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_93 1428 2635 (by decide +kernel)) (Block.ok.part holds34_94 0 2145 (by decide +kernel)))

theorem holds33_79 : Block.ok 8 data33_79 :=
  Block.pass (b := (Block.add (Block.part data34_92 769 3294) (Block.part data34_93 0 1428))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_92 769 3294 (by decide +kernel)) (Block.ok.part holds34_93 0 1428 (by decide +kernel)))

theorem holds33_78 : Block.ok 8 data33_78 :=
  Block.pass (b := (Block.add (Block.part data34_91 42 4021) (Block.part data34_92 0 769))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_91 42 4021 (by decide +kernel)) (Block.ok.part holds34_92 0 769 (by decide +kernel)))

theorem holds33_77 : Block.ok 8 data33_77 :=
  Block.pass (b := (Block.add (Block.part data34_89 3384 679) (Block.add data34_90 (Block.part data34_91 0 42)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_89 3384 679 (by decide +kernel)) (Block.ok.add holds34_90 (Block.ok.part holds34_91 0 42 (by decide +kernel))))

theorem holds33_76 : Block.ok 8 data33_76 :=
  Block.pass (b := (Block.add (Block.part data34_88 2938 1125) (Block.part data34_89 0 3384))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_88 2938 1125 (by decide +kernel)) (Block.ok.part holds34_89 0 3384 (by decide +kernel)))

theorem holds33_75 : Block.ok 8 data33_75 :=
  Block.pass (b := (Block.add (Block.part data34_87 2358 1705) (Block.part data34_88 0 2938))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_87 2358 1705 (by decide +kernel)) (Block.ok.part holds34_88 0 2938 (by decide +kernel)))

theorem holds33_74 : Block.ok 8 data33_74 :=
  Block.pass (b := (Block.add (Block.part data34_86 1862 2201) (Block.part data34_87 0 2358))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_86 1862 2201 (by decide +kernel)) (Block.ok.part holds34_87 0 2358 (by decide +kernel)))

theorem holds33_73 : Block.ok 8 data33_73 :=
  Block.pass (b := (Block.add (Block.part data34_85 1299 2764) (Block.part data34_86 0 1862))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_85 1299 2764 (by decide +kernel)) (Block.ok.part holds34_86 0 1862 (by decide +kernel)))

theorem holds33_72 : Block.ok 8 data33_72 :=
  Block.pass (b := (Block.add (Block.part data34_84 762 3301) (Block.part data34_85 0 1299))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_84 762 3301 (by decide +kernel)) (Block.ok.part holds34_85 0 1299 (by decide +kernel)))

theorem holds33_71 : Block.ok 8 data33_71 :=
  Block.pass (b := (Block.add (Block.part data34_83 130 3933) (Block.part data34_84 0 762))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_83 130 3933 (by decide +kernel)) (Block.ok.part holds34_84 0 762 (by decide +kernel)))

theorem holds33_70 : Block.ok 8 data33_70 :=
  Block.pass (b := (Block.add (Block.part data34_81 3491 572) (Block.add data34_82 (Block.part data34_83 0 130)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_81 3491 572 (by decide +kernel)) (Block.ok.add holds34_82 (Block.ok.part holds34_83 0 130 (by decide +kernel))))

theorem holds33_69 : Block.ok 8 data33_69 :=
  Block.pass (b := (Block.add (Block.part data34_80 2813 1250) (Block.part data34_81 0 3491))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_80 2813 1250 (by decide +kernel)) (Block.ok.part holds34_81 0 3491 (by decide +kernel)))

theorem holds33_68 : Block.ok 8 data33_68 :=
  Block.pass (b := (Block.add (Block.part data34_79 2040 2023) (Block.part data34_80 0 2813))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_79 2040 2023 (by decide +kernel)) (Block.ok.part holds34_80 0 2813 (by decide +kernel)))

theorem holds33_67 : Block.ok 8 data33_67 :=
  Block.pass (b := (Block.add (Block.part data34_78 1364 2699) (Block.part data34_79 0 2040))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_78 1364 2699 (by decide +kernel)) (Block.ok.part holds34_79 0 2040 (by decide +kernel)))
