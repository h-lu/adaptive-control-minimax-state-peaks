module

public import PeakReview.Proofs.Press12.Part00078

/-! Terminal root 12. The kernel checks every transition on 147,454 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds37_120 : Block.ok 12 data37_120 :=
  Block.pass (b := (Block.add (Block.part data38_112 2982 1111) (Block.part data38_113 0 2568))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_112 2982 1111 (by decide +kernel)) (Block.ok.part holds38_113 0 2568 (by decide +kernel)))

theorem holds37_119 : Block.ok 12 data37_119 :=
  Block.pass (b := (Block.add (Block.part data38_111 3093 1000) (Block.part data38_112 0 2982))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_111 3093 1000 (by decide +kernel)) (Block.ok.part holds38_112 0 2982 (by decide +kernel)))

theorem holds37_118 : Block.ok 12 data37_118 :=
  Block.pass (b := (Block.add (Block.part data38_110 3140 953) (Block.part data38_111 0 3093))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_110 3140 953 (by decide +kernel)) (Block.ok.part holds38_111 0 3093 (by decide +kernel)))

theorem holds37_117 : Block.ok 12 data37_117 :=
  Block.pass (b := (Block.add (Block.part data38_109 3203 889) (Block.part data38_110 0 3140))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_109 3203 889 (by decide +kernel)) (Block.ok.part holds38_110 0 3140 (by decide +kernel)))

theorem holds37_116 : Block.ok 12 data37_116 :=
  Block.pass (b := (Block.add (Block.part data38_108 3338 755) (Block.part data38_109 0 3203))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_108 3338 755 (by decide +kernel)) (Block.ok.part holds38_109 0 3203 (by decide +kernel)))

theorem holds37_115 : Block.ok 12 data37_115 :=
  Block.pass (b := (Block.add (Block.part data38_107 3534 559) (Block.part data38_108 0 3338))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_107 3534 559 (by decide +kernel)) (Block.ok.part holds38_108 0 3338 (by decide +kernel)))

theorem holds37_114 : Block.ok 12 data37_114 :=
  Block.pass (b := (Block.add (Block.part data38_106 3711 382) (Block.part data38_107 0 3534))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_106 3711 382 (by decide +kernel)) (Block.ok.part holds38_107 0 3534 (by decide +kernel)))

theorem holds37_113 : Block.ok 12 data37_113 :=
  Block.pass (b := (Block.add (Block.part data38_105 4020 73) (Block.part data38_106 0 3711))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_105 4020 73 (by decide +kernel)) (Block.ok.part holds38_106 0 3711 (by decide +kernel)))

theorem holds37_112 : Block.ok 12 data37_112 :=
  Block.pass (b := (Block.part data38_105 210 3810)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_105 210 3810 (by decide +kernel))

theorem holds37_111 : Block.ok 12 data37_111 :=
  Block.pass (b := (Block.add (Block.part data38_104 658 3435) (Block.part data38_105 0 210))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_104 658 3435 (by decide +kernel)) (Block.ok.part holds38_105 0 210 (by decide +kernel)))

theorem holds37_110 : Block.ok 12 data37_110 :=
  Block.pass (b := (Block.add (Block.part data38_103 847 3246) (Block.part data38_104 0 658))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_103 847 3246 (by decide +kernel)) (Block.ok.part holds38_104 0 658 (by decide +kernel)))

theorem holds37_109 : Block.ok 12 data37_109 :=
  Block.pass (b := (Block.add (Block.part data38_102 1038 3055) (Block.part data38_103 0 847))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_102 1038 3055 (by decide +kernel)) (Block.ok.part holds38_103 0 847 (by decide +kernel)))

theorem holds37_108 : Block.ok 12 data37_108 :=
  Block.pass (b := (Block.add (Block.part data38_101 1301 2791) (Block.part data38_102 0 1038))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_101 1301 2791 (by decide +kernel)) (Block.ok.part holds38_102 0 1038 (by decide +kernel)))

theorem holds37_107 : Block.ok 12 data37_107 :=
  Block.pass (b := (Block.add (Block.part data38_100 1581 2512) (Block.part data38_101 0 1301))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_100 1581 2512 (by decide +kernel)) (Block.ok.part holds38_101 0 1301 (by decide +kernel)))

theorem holds37_106 : Block.ok 12 data37_106 :=
  Block.pass (b := (Block.add (Block.part data38_99 1912 2181) (Block.part data38_100 0 1581))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_99 1912 2181 (by decide +kernel)) (Block.ok.part holds38_100 0 1581 (by decide +kernel)))

theorem holds37_105 : Block.ok 12 data37_105 :=
  Block.pass (b := (Block.add (Block.part data38_98 2284 1809) (Block.part data38_99 0 1912))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_98 2284 1809 (by decide +kernel)) (Block.ok.part holds38_99 0 1912 (by decide +kernel)))

theorem holds37_104 : Block.ok 12 data37_104 :=
  Block.pass (b := (Block.add (Block.part data38_97 2533 1560) (Block.part data38_98 0 2284))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_97 2533 1560 (by decide +kernel)) (Block.ok.part holds38_98 0 2284 (by decide +kernel)))

theorem holds37_103 : Block.ok 12 data37_103 :=
  Block.pass (b := (Block.add (Block.part data38_96 2677 1416) (Block.part data38_97 0 2533))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_96 2677 1416 (by decide +kernel)) (Block.ok.part holds38_97 0 2533 (by decide +kernel)))

theorem holds37_102 : Block.ok 12 data37_102 :=
  Block.pass (b := (Block.add (Block.part data38_95 2775 1318) (Block.part data38_96 0 2677))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_95 2775 1318 (by decide +kernel)) (Block.ok.part holds38_96 0 2677 (by decide +kernel)))

theorem holds37_101 : Block.ok 12 data37_101 :=
  Block.pass (b := (Block.add (Block.part data38_94 2934 1159) (Block.part data38_95 0 2775))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_94 2934 1159 (by decide +kernel)) (Block.ok.part holds38_95 0 2775 (by decide +kernel)))

theorem holds37_100 : Block.ok 12 data37_100 :=
  Block.pass (b := (Block.add (Block.part data38_93 3379 714) (Block.part data38_94 0 2934))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_93 3379 714 (by decide +kernel)) (Block.ok.part holds38_94 0 2934 (by decide +kernel)))

theorem holds37_99 : Block.ok 12 data37_99 :=
  Block.pass (b := (Block.add (Block.part data38_92 3675 417) (Block.part data38_93 0 3379))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_92 3675 417 (by decide +kernel)) (Block.ok.part holds38_93 0 3379 (by decide +kernel)))

theorem holds37_98 : Block.ok 12 data37_98 :=
  Block.pass (b := (Block.add (Block.part data38_91 3883 210) (Block.part data38_92 0 3675))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_91 3883 210 (by decide +kernel)) (Block.ok.part holds38_92 0 3675 (by decide +kernel)))

theorem holds37_97 : Block.ok 12 data37_97 :=
  Block.pass (b := (Block.part data38_91 98 3785)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_91 98 3785 (by decide +kernel))

theorem holds37_96 : Block.ok 12 data37_96 :=
  Block.pass (b := (Block.add (Block.part data38_90 385 3708) (Block.part data38_91 0 98))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_90 385 3708 (by decide +kernel)) (Block.ok.part holds38_91 0 98 (by decide +kernel)))

theorem holds37_95 : Block.ok 12 data37_95 :=
  Block.pass (b := (Block.add (Block.part data38_89 683 3410) (Block.part data38_90 0 385))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_89 683 3410 (by decide +kernel)) (Block.ok.part holds38_90 0 385 (by decide +kernel)))

theorem holds37_94 : Block.ok 12 data37_94 :=
  Block.pass (b := (Block.add (Block.part data38_88 972 3121) (Block.part data38_89 0 683))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_88 972 3121 (by decide +kernel)) (Block.ok.part holds38_89 0 683 (by decide +kernel)))

theorem holds37_93 : Block.ok 12 data37_93 :=
  Block.pass (b := (Block.add (Block.part data38_87 1341 2752) (Block.part data38_88 0 972))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_87 1341 2752 (by decide +kernel)) (Block.ok.part holds38_88 0 972 (by decide +kernel)))

theorem holds37_92 : Block.ok 12 data37_92 :=
  Block.pass (b := (Block.add (Block.part data38_86 1921 2172) (Block.part data38_87 0 1341))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_86 1921 2172 (by decide +kernel)) (Block.ok.part holds38_87 0 1341 (by decide +kernel)))

theorem holds37_91 : Block.ok 12 data37_91 :=
  Block.pass (b := (Block.add (Block.part data38_85 2426 1667) (Block.part data38_86 0 1921))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_85 2426 1667 (by decide +kernel)) (Block.ok.part holds38_86 0 1921 (by decide +kernel)))

theorem holds37_90 : Block.ok 12 data37_90 :=
  Block.pass (b := (Block.add (Block.part data38_84 2949 1143) (Block.part data38_85 0 2426))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_84 2949 1143 (by decide +kernel)) (Block.ok.part holds38_85 0 2426 (by decide +kernel)))

theorem holds37_89 : Block.ok 12 data37_89 :=
  Block.pass (b := (Block.add (Block.part data38_83 3388 705) (Block.part data38_84 0 2949))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_83 3388 705 (by decide +kernel)) (Block.ok.part holds38_84 0 2949 (by decide +kernel)))

theorem holds37_88 : Block.ok 12 data37_88 :=
  Block.pass (b := (Block.add (Block.part data38_82 3917 176) (Block.part data38_83 0 3388))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_82 3917 176 (by decide +kernel)) (Block.ok.part holds38_83 0 3388 (by decide +kernel)))

theorem holds37_87 : Block.ok 12 data37_87 :=
  Block.pass (b := (Block.part data38_82 326 3591)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_82 326 3591 (by decide +kernel))

theorem holds37_86 : Block.ok 12 data37_86 :=
  Block.pass (b := (Block.add (Block.part data38_81 668 3425) (Block.part data38_82 0 326))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_81 668 3425 (by decide +kernel)) (Block.ok.part holds38_82 0 326 (by decide +kernel)))

theorem holds37_85 : Block.ok 12 data37_85 :=
  Block.pass (b := (Block.add (Block.part data38_80 1035 3058) (Block.part data38_81 0 668))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_80 1035 3058 (by decide +kernel)) (Block.ok.part holds38_81 0 668 (by decide +kernel)))
