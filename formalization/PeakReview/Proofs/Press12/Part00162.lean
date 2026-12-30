module

public import PeakReview.Proofs.Press12.Part00156

/-! Terminal root 12. The kernel checks every transition on 147,020 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds34_24 : Block.ok 12 data34_24 :=
  Block.pass (b := (Block.add (Block.part data35_27 3416 659) (Block.part data35_28 0 3934))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_27 3416 659 (by decide +kernel)) (Block.ok.part holds35_28 0 3934 (by decide +kernel)))

theorem holds34_23 : Block.ok 12 data34_23 :=
  Block.pass (b := (Block.add (Block.part data35_26 2749 1327) (Block.part data35_27 0 3416))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_26 2749 1327 (by decide +kernel)) (Block.ok.part holds35_27 0 3416 (by decide +kernel)))

theorem holds34_22 : Block.ok 12 data34_22 :=
  Block.pass (b := (Block.add (Block.part data35_25 2228 1848) (Block.part data35_26 0 2749))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_25 2228 1848 (by decide +kernel)) (Block.ok.part holds35_26 0 2749 (by decide +kernel)))

theorem holds34_21 : Block.ok 12 data34_21 :=
  Block.pass (b := (Block.add (Block.part data35_24 1739 2336) (Block.part data35_25 0 2228))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_24 1739 2336 (by decide +kernel)) (Block.ok.part holds35_25 0 2228 (by decide +kernel)))

theorem holds34_20 : Block.ok 12 data34_20 :=
  Block.pass (b := (Block.add (Block.part data35_23 1160 2916) (Block.part data35_24 0 1739))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_23 1160 2916 (by decide +kernel)) (Block.ok.part holds35_24 0 1739 (by decide +kernel)))

theorem holds34_19 : Block.ok 12 data34_19 :=
  Block.pass (b := (Block.add (Block.part data35_22 535 3541) (Block.part data35_23 0 1160))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_22 535 3541 (by decide +kernel)) (Block.ok.part holds35_23 0 1160 (by decide +kernel)))

theorem holds34_18 : Block.ok 12 data34_18 :=
  Block.pass (b := (Block.add (Block.part data35_20 4038 38) (Block.add data35_21 (Block.part data35_22 0 535)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_20 4038 38 (by decide +kernel)) (Block.ok.add holds35_21 (Block.ok.part holds35_22 0 535 (by decide +kernel))))

theorem holds34_17 : Block.ok 12 data34_17 :=
  Block.pass (b := (Block.add (Block.part data35_19 3518 558) (Block.part data35_20 0 4038))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_19 3518 558 (by decide +kernel)) (Block.ok.part holds35_20 0 4038 (by decide +kernel)))

theorem holds34_16 : Block.ok 12 data34_16 :=
  Block.pass (b := (Block.add (Block.part data35_18 2998 1077) (Block.part data35_19 0 3518))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_18 2998 1077 (by decide +kernel)) (Block.ok.part holds35_19 0 3518 (by decide +kernel)))

theorem holds34_15 : Block.ok 12 data34_15 :=
  Block.pass (b := (Block.add (Block.part data35_17 2519 1557) (Block.part data35_18 0 2998))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_17 2519 1557 (by decide +kernel)) (Block.ok.part holds35_18 0 2998 (by decide +kernel)))

theorem holds34_14 : Block.ok 12 data34_14 :=
  Block.pass (b := (Block.add (Block.part data35_16 2105 1971) (Block.part data35_17 0 2519))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_16 2105 1971 (by decide +kernel)) (Block.ok.part holds35_17 0 2519 (by decide +kernel)))

theorem holds34_13 : Block.ok 12 data34_13 :=
  Block.pass (b := (Block.add (Block.part data35_15 1581 2494) (Block.part data35_16 0 2105))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_15 1581 2494 (by decide +kernel)) (Block.ok.part holds35_16 0 2105 (by decide +kernel)))

theorem holds34_12 : Block.ok 12 data34_12 :=
  Block.pass (b := (Block.add (Block.part data35_14 1158 2918) (Block.part data35_15 0 1581))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_14 1158 2918 (by decide +kernel)) (Block.ok.part holds35_15 0 1581 (by decide +kernel)))

theorem holds34_11 : Block.ok 12 data34_11 :=
  Block.pass (b := (Block.add (Block.part data35_13 515 3561) (Block.part data35_14 0 1158))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_13 515 3561 (by decide +kernel)) (Block.ok.part holds35_14 0 1158 (by decide +kernel)))

theorem holds34_10 : Block.ok 12 data34_10 :=
  Block.pass (b := (Block.add (Block.part data35_11 3970 106) (Block.add data35_12 (Block.part data35_13 0 515)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_11 3970 106 (by decide +kernel)) (Block.ok.add holds35_12 (Block.ok.part holds35_13 0 515 (by decide +kernel))))

theorem holds34_9 : Block.ok 12 data34_9 :=
  Block.pass (b := (Block.add (Block.part data35_10 3185 891) (Block.part data35_11 0 3970))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_10 3185 891 (by decide +kernel)) (Block.ok.part holds35_11 0 3970 (by decide +kernel)))

theorem holds34_8 : Block.ok 12 data34_8 :=
  Block.pass (b := (Block.add (Block.part data35_9 2276 1799) (Block.part data35_10 0 3185))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_9 2276 1799 (by decide +kernel)) (Block.ok.part holds35_10 0 3185 (by decide +kernel)))

theorem holds34_7 : Block.ok 12 data34_7 :=
  Block.pass (b := (Block.add (Block.part data35_8 1329 2747) (Block.part data35_9 0 2276))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_8 1329 2747 (by decide +kernel)) (Block.ok.part holds35_9 0 2276 (by decide +kernel)))

theorem holds34_6 : Block.ok 12 data34_6 :=
  Block.pass (b := (Block.add (Block.part data35_7 488 3588) (Block.part data35_8 0 1329))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_7 488 3588 (by decide +kernel)) (Block.ok.part holds35_8 0 1329 (by decide +kernel)))

theorem holds34_5 : Block.ok 12 data34_5 :=
  Block.pass (b := (Block.add (Block.part data35_5 3663 413) (Block.add data35_6 (Block.part data35_7 0 488)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_5 3663 413 (by decide +kernel)) (Block.ok.add holds35_6 (Block.ok.part holds35_7 0 488 (by decide +kernel))))

theorem holds34_4 : Block.ok 12 data34_4 :=
  Block.pass (b := (Block.add (Block.part data35_4 2821 1255) (Block.part data35_5 0 3663))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_4 2821 1255 (by decide +kernel)) (Block.ok.part holds35_5 0 3663 (by decide +kernel)))

theorem holds34_3 : Block.ok 12 data34_3 :=
  Block.pass (b := (Block.add (Block.part data35_3 2066 2009) (Block.part data35_4 0 2821))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_3 2066 2009 (by decide +kernel)) (Block.ok.part holds35_4 0 2821 (by decide +kernel)))

theorem holds34_2 : Block.ok 12 data34_2 :=
  Block.pass (b := (Block.add (Block.part data35_2 1210 2866) (Block.part data35_3 0 2066))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_2 1210 2866 (by decide +kernel)) (Block.ok.part holds35_3 0 2066 (by decide +kernel)))

theorem holds34_1 : Block.ok 12 data34_1 :=
  Block.pass (b := (Block.add (Block.part data35_1 495 3581) (Block.part data35_2 0 1210))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_1 495 3581 (by decide +kernel)) (Block.ok.part holds35_2 0 1210 (by decide +kernel)))

theorem holds34_0 : Block.ok 12 data34_0 :=
  Block.pass (b := (Block.add data35_0 (Block.part data35_1 0 495))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add holds35_0 (Block.ok.part holds35_1 0 495 (by decide +kernel)))

theorem holds33_97 : Block.ok 12 data33_97 :=
  Block.pass (b := (Block.add (Block.part data34_108 3794 288) data34_109)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_108 3794 288 (by decide +kernel)) holds34_109)

theorem holds33_96 : Block.ok 12 data33_96 :=
  Block.pass (b := (Block.add (Block.part data34_107 3509 574) (Block.part data34_108 0 3794))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_107 3509 574 (by decide +kernel)) (Block.ok.part holds34_108 0 3794 (by decide +kernel)))

theorem holds33_95 : Block.ok 12 data33_95 :=
  Block.pass (b := (Block.add (Block.part data34_106 3245 837) (Block.part data34_107 0 3509))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_106 3245 837 (by decide +kernel)) (Block.ok.part holds34_107 0 3509 (by decide +kernel)))

theorem holds33_94 : Block.ok 12 data33_94 :=
  Block.pass (b := (Block.add (Block.part data34_105 2910 1173) (Block.part data34_106 0 3245))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_105 2910 1173 (by decide +kernel)) (Block.ok.part holds34_106 0 3245 (by decide +kernel)))

theorem holds33_93 : Block.ok 12 data33_93 :=
  Block.pass (b := (Block.add (Block.part data34_104 2529 1553) (Block.part data34_105 0 2910))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_104 2529 1553 (by decide +kernel)) (Block.ok.part holds34_105 0 2910 (by decide +kernel)))

theorem holds33_92 : Block.ok 12 data33_92 :=
  Block.pass (b := (Block.add (Block.part data34_103 2230 1853) (Block.part data34_104 0 2529))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_103 2230 1853 (by decide +kernel)) (Block.ok.part holds34_104 0 2529 (by decide +kernel)))

theorem holds33_91 : Block.ok 12 data33_91 :=
  Block.pass (b := (Block.add (Block.part data34_102 1931 2151) (Block.part data34_103 0 2230))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_102 1931 2151 (by decide +kernel)) (Block.ok.part holds34_103 0 2230 (by decide +kernel)))

theorem holds33_90 : Block.ok 12 data33_90 :=
  Block.pass (b := (Block.add (Block.part data34_101 1514 2569) (Block.part data34_102 0 1931))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_101 1514 2569 (by decide +kernel)) (Block.ok.part holds34_102 0 1931 (by decide +kernel)))

theorem holds33_89 : Block.ok 12 data33_89 :=
  Block.pass (b := (Block.add (Block.part data34_100 1320 2762) (Block.part data34_101 0 1514))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_100 1320 2762 (by decide +kernel)) (Block.ok.part holds34_101 0 1514 (by decide +kernel)))

theorem holds33_88 : Block.ok 12 data33_88 :=
  Block.pass (b := (Block.add (Block.part data34_99 1179 2904) (Block.part data34_100 0 1320))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_99 1179 2904 (by decide +kernel)) (Block.ok.part holds34_100 0 1320 (by decide +kernel)))

theorem holds33_87 : Block.ok 12 data33_87 :=
  Block.pass (b := (Block.add (Block.part data34_98 781 3301) (Block.part data34_99 0 1179))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_98 781 3301 (by decide +kernel)) (Block.ok.part holds34_99 0 1179 (by decide +kernel)))
