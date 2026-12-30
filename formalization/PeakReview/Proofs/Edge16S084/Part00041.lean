module

public import PeakReview.Proofs.Edge16S084.Part00034

/-! Terminal root 16. The kernel checks every transition on 168,485 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_12 327 3687) (Block.part data21_13 0 303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 327 3687 (by decide +kernel)) (Block.ok.part holds21_13 0 303 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_11 397 3617) (Block.part data21_12 0 327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 397 3617 (by decide +kernel)) (Block.ok.part holds21_12 0 327 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_10 569 3445) (Block.part data21_11 0 397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 569 3445 (by decide +kernel)) (Block.ok.part holds21_11 0 397 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_9 627 3387) (Block.part data21_10 0 569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 627 3387 (by decide +kernel)) (Block.ok.part holds21_10 0 569 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_8 772 3242) (Block.part data21_9 0 627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 772 3242 (by decide +kernel)) (Block.ok.part holds21_9 0 627 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_7 1143 2871) (Block.part data21_8 0 772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1143 2871 (by decide +kernel)) (Block.ok.part holds21_8 0 772 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_6 1436 2578) (Block.part data21_7 0 1143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1436 2578 (by decide +kernel)) (Block.ok.part holds21_7 0 1143 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_5 1628 2386) (Block.part data21_6 0 1436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 1628 2386 (by decide +kernel)) (Block.ok.part holds21_6 0 1436 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 2000 2014) (Block.part data21_5 0 1628))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2000 2014 (by decide +kernel)) (Block.ok.part holds21_5 0 1628 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 2523 1491) (Block.part data21_4 0 2000))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2523 1491 (by decide +kernel)) (Block.ok.part holds21_4 0 2000 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 2952 1062) (Block.part data21_3 0 2523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2952 1062 (by decide +kernel)) (Block.ok.part holds21_3 0 2523 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 3333 681) (Block.part data21_2 0 2952))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3333 681 (by decide +kernel)) (Block.ok.part holds21_2 0 2952 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3669 344) (Block.part data21_1 0 3333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3669 344 (by decide +kernel)) (Block.ok.part holds21_1 0 3333 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3669)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3669 (by decide +kernel))

theorem holds19_98 : Block.ok 16 data19_98 :=
  Block.pass (b := (Block.part data20_110 142 3871)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_110 142 3871 (by decide +kernel))

theorem holds19_97 : Block.ok 16 data19_97 :=
  Block.pass (b := (Block.add (Block.part data20_108 3981 32) (Block.add data20_109 (Block.part data20_110 0 142)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_108 3981 32 (by decide +kernel)) (Block.ok.add holds20_109 (Block.ok.part holds20_110 0 142 (by decide +kernel))))

theorem holds19_96 : Block.ok 16 data19_96 :=
  Block.pass (b := (Block.add (Block.part data20_107 3686 327) (Block.part data20_108 0 3981))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_107 3686 327 (by decide +kernel)) (Block.ok.part holds20_108 0 3981 (by decide +kernel)))

theorem holds19_95 : Block.ok 16 data19_95 :=
  Block.pass (b := (Block.add (Block.part data20_106 3317 696) (Block.part data20_107 0 3686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_106 3317 696 (by decide +kernel)) (Block.ok.part holds20_107 0 3686 (by decide +kernel)))

theorem holds19_94 : Block.ok 16 data19_94 :=
  Block.pass (b := (Block.add (Block.part data20_105 2701 1312) (Block.part data20_106 0 3317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_105 2701 1312 (by decide +kernel)) (Block.ok.part holds20_106 0 3317 (by decide +kernel)))

theorem holds19_93 : Block.ok 16 data19_93 :=
  Block.pass (b := (Block.add (Block.part data20_104 2169 1844) (Block.part data20_105 0 2701))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_104 2169 1844 (by decide +kernel)) (Block.ok.part holds20_105 0 2701 (by decide +kernel)))

theorem holds19_92 : Block.ok 16 data19_92 :=
  Block.pass (b := (Block.add (Block.part data20_103 1656 2357) (Block.part data20_104 0 2169))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_103 1656 2357 (by decide +kernel)) (Block.ok.part holds20_104 0 2169 (by decide +kernel)))

theorem holds19_91 : Block.ok 16 data19_91 :=
  Block.pass (b := (Block.add (Block.part data20_102 1154 2859) (Block.part data20_103 0 1656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_102 1154 2859 (by decide +kernel)) (Block.ok.part holds20_103 0 1656 (by decide +kernel)))

theorem holds19_90 : Block.ok 16 data19_90 :=
  Block.pass (b := (Block.add (Block.part data20_101 786 3227) (Block.part data20_102 0 1154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_101 786 3227 (by decide +kernel)) (Block.ok.part holds20_102 0 1154 (by decide +kernel)))

theorem holds19_89 : Block.ok 16 data19_89 :=
  Block.pass (b := (Block.add (Block.part data20_100 443 3569) (Block.part data20_101 0 786))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_100 443 3569 (by decide +kernel)) (Block.ok.part holds20_101 0 786 (by decide +kernel)))

theorem holds19_88 : Block.ok 16 data19_88 :=
  Block.pass (b := (Block.add (Block.part data20_98 3936 77) (Block.add data20_99 (Block.part data20_100 0 443)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_98 3936 77 (by decide +kernel)) (Block.ok.add holds20_99 (Block.ok.part holds20_100 0 443 (by decide +kernel))))

theorem holds19_87 : Block.ok 16 data19_87 :=
  Block.pass (b := (Block.add (Block.part data20_97 3225 788) (Block.part data20_98 0 3936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_97 3225 788 (by decide +kernel)) (Block.ok.part holds20_98 0 3936 (by decide +kernel)))

theorem holds19_86 : Block.ok 16 data19_86 :=
  Block.pass (b := (Block.add (Block.part data20_96 2522 1491) (Block.part data20_97 0 3225))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_96 2522 1491 (by decide +kernel)) (Block.ok.part holds20_97 0 3225 (by decide +kernel)))

theorem holds19_85 : Block.ok 16 data19_85 :=
  Block.pass (b := (Block.add (Block.part data20_95 1640 2373) (Block.part data20_96 0 2522))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_95 1640 2373 (by decide +kernel)) (Block.ok.part holds20_96 0 2522 (by decide +kernel)))

theorem holds19_84 : Block.ok 16 data19_84 :=
  Block.pass (b := (Block.add (Block.part data20_94 1145 2868) (Block.part data20_95 0 1640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_94 1145 2868 (by decide +kernel)) (Block.ok.part holds20_95 0 1640 (by decide +kernel)))

theorem holds19_83 : Block.ok 16 data19_83 :=
  Block.pass (b := (Block.add (Block.part data20_93 569 3444) (Block.part data20_94 0 1145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_93 569 3444 (by decide +kernel)) (Block.ok.part holds20_94 0 1145 (by decide +kernel)))

theorem holds19_82 : Block.ok 16 data19_82 :=
  Block.pass (b := (Block.add (Block.part data20_92 29 3984) (Block.part data20_93 0 569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_92 29 3984 (by decide +kernel)) (Block.ok.part holds20_93 0 569 (by decide +kernel)))

theorem holds19_81 : Block.ok 16 data19_81 :=
  Block.pass (b := (Block.add (Block.part data20_90 3413 599) (Block.add data20_91 (Block.part data20_92 0 29)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_90 3413 599 (by decide +kernel)) (Block.ok.add holds20_91 (Block.ok.part holds20_92 0 29 (by decide +kernel))))

theorem holds19_80 : Block.ok 16 data19_80 :=
  Block.pass (b := (Block.add (Block.part data20_89 2781 1232) (Block.part data20_90 0 3413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_89 2781 1232 (by decide +kernel)) (Block.ok.part holds20_90 0 3413 (by decide +kernel)))

theorem holds19_79 : Block.ok 16 data19_79 :=
  Block.pass (b := (Block.add (Block.part data20_88 2136 1877) (Block.part data20_89 0 2781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_88 2136 1877 (by decide +kernel)) (Block.ok.part holds20_89 0 2781 (by decide +kernel)))

theorem holds19_78 : Block.ok 16 data19_78 :=
  Block.pass (b := (Block.add (Block.part data20_87 1446 2567) (Block.part data20_88 0 2136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_87 1446 2567 (by decide +kernel)) (Block.ok.part holds20_88 0 2136 (by decide +kernel)))

theorem holds19_77 : Block.ok 16 data19_77 :=
  Block.pass (b := (Block.add (Block.part data20_86 784 3229) (Block.part data20_87 0 1446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_86 784 3229 (by decide +kernel)) (Block.ok.part holds20_87 0 1446 (by decide +kernel)))

theorem holds19_76 : Block.ok 16 data19_76 :=
  Block.pass (b := (Block.add (Block.part data20_85 195 3818) (Block.part data20_86 0 784))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_85 195 3818 (by decide +kernel)) (Block.ok.part holds20_86 0 784 (by decide +kernel)))

theorem holds19_75 : Block.ok 16 data19_75 :=
  Block.pass (b := (Block.add (Block.part data20_83 3530 483) (Block.add data20_84 (Block.part data20_85 0 195)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_83 3530 483 (by decide +kernel)) (Block.ok.add holds20_84 (Block.ok.part holds20_85 0 195 (by decide +kernel))))

theorem holds19_74 : Block.ok 16 data19_74 :=
  Block.pass (b := (Block.add (Block.part data20_82 2927 1086) (Block.part data20_83 0 3530))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_82 2927 1086 (by decide +kernel)) (Block.ok.part holds20_83 0 3530 (by decide +kernel)))

theorem holds19_73 : Block.ok 16 data19_73 :=
  Block.pass (b := (Block.add (Block.part data20_81 2248 1765) (Block.part data20_82 0 2927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_81 2248 1765 (by decide +kernel)) (Block.ok.part holds20_82 0 2927 (by decide +kernel)))

theorem holds19_72 : Block.ok 16 data19_72 :=
  Block.pass (b := (Block.add (Block.part data20_80 1541 2471) (Block.part data20_81 0 2248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_80 1541 2471 (by decide +kernel)) (Block.ok.part holds20_81 0 2248 (by decide +kernel)))

theorem holds19_71 : Block.ok 16 data19_71 :=
  Block.pass (b := (Block.add (Block.part data20_79 744 3269) (Block.part data20_80 0 1541))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_79 744 3269 (by decide +kernel)) (Block.ok.part holds20_80 0 1541 (by decide +kernel)))
