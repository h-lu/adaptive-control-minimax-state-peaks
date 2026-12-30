module

public import PeakReview.Proofs.Press12.Part00174

/-! Terminal root 12. The kernel checks every transition on 146,817 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds33_14 : Block.ok 12 data33_14 :=
  Block.pass (b := (Block.add (Block.part data34_16 718 3364) (Block.part data34_17 0 1030))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_16 718 3364 (by decide +kernel)) (Block.ok.part holds34_17 0 1030 (by decide +kernel)))

theorem holds33_13 : Block.ok 12 data33_13 :=
  Block.pass (b := (Block.add (Block.part data34_15 188 3895) (Block.part data34_16 0 718))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_15 188 3895 (by decide +kernel)) (Block.ok.part holds34_16 0 718 (by decide +kernel)))

theorem holds33_12 : Block.ok 12 data33_12 :=
  Block.pass (b := (Block.add (Block.part data34_13 3746 337) (Block.add data34_14 (Block.part data34_15 0 188)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_13 3746 337 (by decide +kernel)) (Block.ok.add holds34_14 (Block.ok.part holds34_15 0 188 (by decide +kernel))))

theorem holds33_11 : Block.ok 12 data33_11 :=
  Block.pass (b := (Block.add (Block.part data34_12 3338 744) (Block.part data34_13 0 3746))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_12 3338 744 (by decide +kernel)) (Block.ok.part holds34_13 0 3746 (by decide +kernel)))

theorem holds33_10 : Block.ok 12 data33_10 :=
  Block.pass (b := (Block.add (Block.part data34_11 2899 1184) (Block.part data34_12 0 3338))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_11 2899 1184 (by decide +kernel)) (Block.ok.part holds34_12 0 3338 (by decide +kernel)))

theorem holds33_9 : Block.ok 12 data33_9 :=
  Block.pass (b := (Block.add (Block.part data34_10 2530 1552) (Block.part data34_11 0 2899))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_10 2530 1552 (by decide +kernel)) (Block.ok.part holds34_11 0 2899 (by decide +kernel)))

theorem holds33_8 : Block.ok 12 data33_8 :=
  Block.pass (b := (Block.add (Block.part data34_9 1843 2240) (Block.part data34_10 0 2530))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_9 1843 2240 (by decide +kernel)) (Block.ok.part holds34_10 0 2530 (by decide +kernel)))

theorem holds33_7 : Block.ok 12 data33_7 :=
  Block.pass (b := (Block.add (Block.part data34_8 1159 2923) (Block.part data34_9 0 1843))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_8 1159 2923 (by decide +kernel)) (Block.ok.part holds34_9 0 1843 (by decide +kernel)))

theorem holds33_6 : Block.ok 12 data33_6 :=
  Block.pass (b := (Block.add (Block.part data34_7 412 3671) (Block.part data34_8 0 1159))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_7 412 3671 (by decide +kernel)) (Block.ok.part holds34_8 0 1159 (by decide +kernel)))

theorem holds33_5 : Block.ok 12 data33_5 :=
  Block.pass (b := (Block.add (Block.part data34_5 3559 524) (Block.add data34_6 (Block.part data34_7 0 412)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_5 3559 524 (by decide +kernel)) (Block.ok.add holds34_6 (Block.ok.part holds34_7 0 412 (by decide +kernel))))

theorem holds33_4 : Block.ok 12 data33_4 :=
  Block.pass (b := (Block.add (Block.part data34_4 2754 1328) (Block.part data34_5 0 3559))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_4 2754 1328 (by decide +kernel)) (Block.ok.part holds34_5 0 3559 (by decide +kernel)))

theorem holds33_3 : Block.ok 12 data33_3 :=
  Block.pass (b := (Block.add (Block.part data34_3 1909 2174) (Block.part data34_4 0 2754))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_3 1909 2174 (by decide +kernel)) (Block.ok.part holds34_4 0 2754 (by decide +kernel)))

theorem holds33_2 : Block.ok 12 data33_2 :=
  Block.pass (b := (Block.add (Block.part data34_2 1041 3041) (Block.part data34_3 0 1909))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_2 1041 3041 (by decide +kernel)) (Block.ok.part holds34_3 0 1909 (by decide +kernel)))

theorem holds33_1 : Block.ok 12 data33_1 :=
  Block.pass (b := (Block.add (Block.part data34_1 484 3599) (Block.part data34_2 0 1041))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_1 484 3599 (by decide +kernel)) (Block.ok.part holds34_2 0 1041 (by decide +kernel)))

theorem holds33_0 : Block.ok 12 data33_0 :=
  Block.pass (b := (Block.add data34_0 (Block.part data34_1 0 484))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add holds34_0 (Block.ok.part holds34_1 0 484 (by decide +kernel)))

theorem holds32_85 : Block.ok 12 data32_85 :=
  Block.pass (b := (Block.add (Block.part data33_96 3701 386) data33_97)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_96 3701 386 (by decide +kernel)) holds33_97)

theorem holds32_84 : Block.ok 12 data32_84 :=
  Block.pass (b := (Block.add (Block.part data33_95 3366 721) (Block.part data33_96 0 3701))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_95 3366 721 (by decide +kernel)) (Block.ok.part holds33_96 0 3701 (by decide +kernel)))

theorem holds32_83 : Block.ok 12 data32_83 :=
  Block.pass (b := (Block.add (Block.part data33_94 2991 1096) (Block.part data33_95 0 3366))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_94 2991 1096 (by decide +kernel)) (Block.ok.part holds33_95 0 3366 (by decide +kernel)))

theorem holds32_82 : Block.ok 12 data32_82 :=
  Block.pass (b := (Block.add (Block.part data33_93 2656 1431) (Block.part data33_94 0 2991))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_93 2656 1431 (by decide +kernel)) (Block.ok.part holds33_94 0 2991 (by decide +kernel)))

theorem holds32_81 : Block.ok 12 data32_81 :=
  Block.pass (b := (Block.add (Block.part data33_92 2382 1705) (Block.part data33_93 0 2656))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_92 2382 1705 (by decide +kernel)) (Block.ok.part holds33_93 0 2656 (by decide +kernel)))

theorem holds32_80 : Block.ok 12 data32_80 :=
  Block.pass (b := (Block.add (Block.part data33_91 1917 2170) (Block.part data33_92 0 2382))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_91 1917 2170 (by decide +kernel)) (Block.ok.part holds33_92 0 2382 (by decide +kernel)))

theorem holds32_79 : Block.ok 12 data32_79 :=
  Block.pass (b := (Block.add (Block.part data33_90 1418 2669) (Block.part data33_91 0 1917))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_90 1418 2669 (by decide +kernel)) (Block.ok.part holds33_91 0 1917 (by decide +kernel)))

theorem holds32_78 : Block.ok 12 data32_78 :=
  Block.pass (b := (Block.add (Block.part data33_89 951 3136) (Block.part data33_90 0 1418))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_89 951 3136 (by decide +kernel)) (Block.ok.part holds33_90 0 1418 (by decide +kernel)))

theorem holds32_77 : Block.ok 12 data32_77 :=
  Block.pass (b := (Block.add (Block.part data33_88 465 3622) (Block.part data33_89 0 951))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_88 465 3622 (by decide +kernel)) (Block.ok.part holds33_89 0 951 (by decide +kernel)))

theorem holds32_76 : Block.ok 12 data32_76 :=
  Block.pass (b := (Block.add (Block.part data33_87 88 3999) (Block.part data33_88 0 465))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_87 88 3999 (by decide +kernel)) (Block.ok.part holds33_88 0 465 (by decide +kernel)))

theorem holds32_75 : Block.ok 12 data32_75 :=
  Block.pass (b := (Block.add (Block.part data33_85 3667 420) (Block.add data33_86 (Block.part data33_87 0 88)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_85 3667 420 (by decide +kernel)) (Block.ok.add holds33_86 (Block.ok.part holds33_87 0 88 (by decide +kernel))))

theorem holds32_74 : Block.ok 12 data32_74 :=
  Block.pass (b := (Block.add (Block.part data33_84 3149 938) (Block.part data33_85 0 3667))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_84 3149 938 (by decide +kernel)) (Block.ok.part holds33_85 0 3667 (by decide +kernel)))

theorem holds32_73 : Block.ok 12 data32_73 :=
  Block.pass (b := (Block.add (Block.part data33_83 2609 1478) (Block.part data33_84 0 3149))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_83 2609 1478 (by decide +kernel)) (Block.ok.part holds33_84 0 3149 (by decide +kernel)))

theorem holds32_72 : Block.ok 12 data32_72 :=
  Block.pass (b := (Block.add (Block.part data33_82 2064 2023) (Block.part data33_83 0 2609))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_82 2064 2023 (by decide +kernel)) (Block.ok.part holds33_83 0 2609 (by decide +kernel)))

theorem holds32_71 : Block.ok 12 data32_71 :=
  Block.pass (b := (Block.add (Block.part data33_81 1492 2595) (Block.part data33_82 0 2064))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_81 1492 2595 (by decide +kernel)) (Block.ok.part holds33_82 0 2064 (by decide +kernel)))

theorem holds32_70 : Block.ok 12 data32_70 :=
  Block.pass (b := (Block.add (Block.part data33_80 813 3274) (Block.part data33_81 0 1492))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_80 813 3274 (by decide +kernel)) (Block.ok.part holds33_81 0 1492 (by decide +kernel)))

theorem holds32_69 : Block.ok 12 data32_69 :=
  Block.pass (b := (Block.add (Block.part data33_79 102 3985) (Block.part data33_80 0 813))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_79 102 3985 (by decide +kernel)) (Block.ok.part holds33_80 0 813 (by decide +kernel)))

theorem holds32_68 : Block.ok 12 data32_68 :=
  Block.pass (b := (Block.add (Block.part data33_77 3522 565) (Block.add data33_78 (Block.part data33_79 0 102)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_77 3522 565 (by decide +kernel)) (Block.ok.add holds33_78 (Block.ok.part holds33_79 0 102 (by decide +kernel))))

theorem holds32_67 : Block.ok 12 data32_67 :=
  Block.pass (b := (Block.add (Block.part data33_76 2831 1256) (Block.part data33_77 0 3522))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_76 2831 1256 (by decide +kernel)) (Block.ok.part holds33_77 0 3522 (by decide +kernel)))

theorem holds32_66 : Block.ok 12 data32_66 :=
  Block.pass (b := (Block.add (Block.part data33_75 2061 2026) (Block.part data33_76 0 2831))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_75 2061 2026 (by decide +kernel)) (Block.ok.part holds33_76 0 2831 (by decide +kernel)))

theorem holds32_65 : Block.ok 12 data32_65 :=
  Block.pass (b := (Block.add (Block.part data33_74 1264 2823) (Block.part data33_75 0 2061))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_74 1264 2823 (by decide +kernel)) (Block.ok.part holds33_75 0 2061 (by decide +kernel)))
