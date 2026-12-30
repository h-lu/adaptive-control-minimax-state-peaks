module

public import PeakReview.Proofs.Press12.Part00054

/-! Terminal root 12. The kernel checks every transition on 147,343 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds38_118 : Block.ok 12 data38_118 :=
  Block.pass (b := (Block.part data39_97 220 3100)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_97 220 3100 (by decide +kernel))

theorem holds38_117 : Block.ok 12 data38_117 :=
  Block.pass (b := (Block.add (Block.part data39_96 1179 2907) (Block.part data39_97 0 220))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_96 1179 2907 (by decide +kernel)) (Block.ok.part holds39_97 0 220 (by decide +kernel)))

theorem holds38_116 : Block.ok 12 data38_116 :=
  Block.pass (b := (Block.add (Block.part data39_95 2041 2044) (Block.part data39_96 0 1179))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_95 2041 2044 (by decide +kernel)) (Block.ok.part holds39_96 0 1179 (by decide +kernel)))

theorem holds38_115 : Block.ok 12 data38_115 :=
  Block.pass (b := (Block.add (Block.part data39_94 2918 1168) (Block.part data39_95 0 2041))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_94 2918 1168 (by decide +kernel)) (Block.ok.part holds39_95 0 2041 (by decide +kernel)))

theorem holds38_114 : Block.ok 12 data38_114 :=
  Block.pass (b := (Block.add (Block.part data39_93 3740 346) (Block.part data39_94 0 2918))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_93 3740 346 (by decide +kernel)) (Block.ok.part holds39_94 0 2918 (by decide +kernel)))

theorem holds38_113 : Block.ok 12 data38_113 :=
  Block.pass (b := (Block.part data39_93 543 3197)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_93 543 3197 (by decide +kernel))

theorem holds38_112 : Block.ok 12 data38_112 :=
  Block.pass (b := (Block.add (Block.part data39_92 1373 2712) (Block.part data39_93 0 543))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_92 1373 2712 (by decide +kernel)) (Block.ok.part holds39_93 0 543 (by decide +kernel)))

theorem holds38_111 : Block.ok 12 data38_111 :=
  Block.pass (b := (Block.add (Block.part data39_91 1992 2094) (Block.part data39_92 0 1373))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_91 1992 2094 (by decide +kernel)) (Block.ok.part holds39_92 0 1373 (by decide +kernel)))

theorem holds38_110 : Block.ok 12 data38_110 :=
  Block.pass (b := (Block.add (Block.part data39_90 2810 1276) (Block.part data39_91 0 1992))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_90 2810 1276 (by decide +kernel)) (Block.ok.part holds39_91 0 1992 (by decide +kernel)))

theorem holds38_109 : Block.ok 12 data38_109 :=
  Block.pass (b := (Block.add (Block.part data39_89 3641 444) (Block.part data39_90 0 2810))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_89 3641 444 (by decide +kernel)) (Block.ok.part holds39_90 0 2810 (by decide +kernel)))

theorem holds38_108 : Block.ok 12 data38_108 :=
  Block.pass (b := (Block.part data39_89 389 3252)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_89 389 3252 (by decide +kernel))

theorem holds38_107 : Block.ok 12 data38_107 :=
  Block.pass (b := (Block.add (Block.part data39_88 1080 3006) (Block.part data39_89 0 389))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_88 1080 3006 (by decide +kernel)) (Block.ok.part holds39_89 0 389 (by decide +kernel)))

theorem holds38_106 : Block.ok 12 data38_106 :=
  Block.pass (b := (Block.add (Block.part data39_87 1824 2261) (Block.part data39_88 0 1080))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_87 1824 2261 (by decide +kernel)) (Block.ok.part holds39_88 0 1080 (by decide +kernel)))

theorem holds38_105 : Block.ok 12 data38_105 :=
  Block.pass (b := (Block.add (Block.part data39_86 2657 1429) (Block.part data39_87 0 1824))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_86 2657 1429 (by decide +kernel)) (Block.ok.part holds39_87 0 1824 (by decide +kernel)))

theorem holds38_104 : Block.ok 12 data38_104 :=
  Block.pass (b := (Block.add (Block.part data39_85 3232 854) (Block.part data39_86 0 2657))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_85 3232 854 (by decide +kernel)) (Block.ok.part holds39_86 0 2657 (by decide +kernel)))

theorem holds38_103 : Block.ok 12 data38_103 :=
  Block.pass (b := (Block.add (Block.part data39_84 3812 273) (Block.part data39_85 0 3232))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_84 3812 273 (by decide +kernel)) (Block.ok.part holds39_85 0 3232 (by decide +kernel)))

theorem holds38_102 : Block.ok 12 data38_102 :=
  Block.pass (b := (Block.part data39_84 291 3521)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_84 291 3521 (by decide +kernel))

theorem holds38_101 : Block.ok 12 data38_101 :=
  Block.pass (b := (Block.add (Block.part data39_83 890 3196) (Block.part data39_84 0 291))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_83 890 3196 (by decide +kernel)) (Block.ok.part holds39_84 0 291 (by decide +kernel)))

theorem holds38_100 : Block.ok 12 data38_100 :=
  Block.pass (b := (Block.add (Block.part data39_82 1568 2518) (Block.part data39_83 0 890))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_82 1568 2518 (by decide +kernel)) (Block.ok.part holds39_83 0 890 (by decide +kernel)))

theorem holds38_99 : Block.ok 12 data38_99 :=
  Block.pass (b := (Block.add (Block.part data39_81 2154 1931) (Block.part data39_82 0 1568))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_81 2154 1931 (by decide +kernel)) (Block.ok.part holds39_82 0 1568 (by decide +kernel)))

theorem holds38_98 : Block.ok 12 data38_98 :=
  Block.pass (b := (Block.add (Block.part data39_80 2903 1183) (Block.part data39_81 0 2154))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_80 2903 1183 (by decide +kernel)) (Block.ok.part holds39_81 0 2154 (by decide +kernel)))

theorem holds38_97 : Block.ok 12 data38_97 :=
  Block.pass (b := (Block.add (Block.part data39_79 3593 492) (Block.part data39_80 0 2903))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_79 3593 492 (by decide +kernel)) (Block.ok.part holds39_80 0 2903 (by decide +kernel)))

theorem holds38_96 : Block.ok 12 data38_96 :=
  Block.pass (b := (Block.part data39_79 173 3420)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_79 173 3420 (by decide +kernel))

theorem holds38_95 : Block.ok 12 data38_95 :=
  Block.pass (b := (Block.add (Block.part data39_78 929 3157) (Block.part data39_79 0 173))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_78 929 3157 (by decide +kernel)) (Block.ok.part holds39_79 0 173 (by decide +kernel)))

theorem holds38_94 : Block.ok 12 data38_94 :=
  Block.pass (b := (Block.add (Block.part data39_77 1887 2199) (Block.part data39_78 0 929))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_77 1887 2199 (by decide +kernel)) (Block.ok.part holds39_78 0 929 (by decide +kernel)))

theorem holds38_93 : Block.ok 12 data38_93 :=
  Block.pass (b := (Block.add (Block.part data39_76 2656 1429) (Block.part data39_77 0 1887))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_76 2656 1429 (by decide +kernel)) (Block.ok.part holds39_77 0 1887 (by decide +kernel)))

theorem holds38_92 : Block.ok 12 data38_92 :=
  Block.pass (b := (Block.add (Block.part data39_75 3503 583) (Block.part data39_76 0 2656))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_75 3503 583 (by decide +kernel)) (Block.ok.part holds39_76 0 2656 (by decide +kernel)))

theorem holds38_91 : Block.ok 12 data38_91 :=
  Block.pass (b := (Block.part data39_75 234 3269)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_75 234 3269 (by decide +kernel))

theorem holds38_90 : Block.ok 12 data38_90 :=
  Block.pass (b := (Block.add (Block.part data39_74 890 3196) (Block.part data39_75 0 234))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_74 890 3196 (by decide +kernel)) (Block.ok.part holds39_75 0 234 (by decide +kernel)))

theorem holds38_89 : Block.ok 12 data38_89 :=
  Block.pass (b := (Block.add (Block.part data39_73 1388 2697) (Block.part data39_74 0 890))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_73 1388 2697 (by decide +kernel)) (Block.ok.part holds39_74 0 890 (by decide +kernel)))

theorem holds38_88 : Block.ok 12 data38_88 :=
  Block.pass (b := (Block.add (Block.part data39_72 1889 2197) (Block.part data39_73 0 1388))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_72 1889 2197 (by decide +kernel)) (Block.ok.part holds39_73 0 1388 (by decide +kernel)))

theorem holds38_87 : Block.ok 12 data38_87 :=
  Block.pass (b := (Block.add (Block.part data39_71 2367 1719) (Block.part data39_72 0 1889))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_71 2367 1719 (by decide +kernel)) (Block.ok.part holds39_72 0 1889 (by decide +kernel)))

theorem holds38_86 : Block.ok 12 data38_86 :=
  Block.pass (b := (Block.add (Block.part data39_70 3002 1083) (Block.part data39_71 0 2367))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_70 3002 1083 (by decide +kernel)) (Block.ok.part holds39_71 0 2367 (by decide +kernel)))

theorem holds38_85 : Block.ok 12 data38_85 :=
  Block.pass (b := (Block.add (Block.part data39_69 3530 556) (Block.part data39_70 0 3002))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_69 3530 556 (by decide +kernel)) (Block.ok.part holds39_70 0 3002 (by decide +kernel)))

theorem holds38_84 : Block.ok 12 data38_84 :=
  Block.pass (b := (Block.part data39_69 265 3265)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_69 265 3265 (by decide +kernel))

theorem holds38_83 : Block.ok 12 data38_83 :=
  Block.pass (b := (Block.add (Block.part data39_68 1175 2910) (Block.part data39_69 0 265))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_68 1175 2910 (by decide +kernel)) (Block.ok.part holds39_69 0 265 (by decide +kernel)))
