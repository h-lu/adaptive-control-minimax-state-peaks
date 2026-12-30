module

public import PeakReview.Proofs.Press8.Part00103

/-! Terminal root 8. The kernel checks every transition on 146,614 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds38_122 : Block.ok 8 data38_122 :=
  Block.pass (b := (Block.add (Block.part data39_107 1778 2317) (Block.part data39_108 0 1694))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_107 1778 2317 (by decide +kernel)) (Block.ok.part holds39_108 0 1694 (by decide +kernel)))

theorem holds38_121 : Block.ok 8 data38_121 :=
  Block.pass (b := (Block.add (Block.part data39_106 1925 2170) (Block.part data39_107 0 1778))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_106 1925 2170 (by decide +kernel)) (Block.ok.part holds39_107 0 1778 (by decide +kernel)))

theorem holds38_120 : Block.ok 8 data38_120 :=
  Block.pass (b := (Block.add (Block.part data39_105 2196 1898) (Block.part data39_106 0 1925))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_105 2196 1898 (by decide +kernel)) (Block.ok.part holds39_106 0 1925 (by decide +kernel)))

theorem holds38_119 : Block.ok 8 data38_119 :=
  Block.pass (b := (Block.add (Block.part data39_104 2400 1695) (Block.part data39_105 0 2196))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_104 2400 1695 (by decide +kernel)) (Block.ok.part holds39_105 0 2196 (by decide +kernel)))

theorem holds38_118 : Block.ok 8 data38_118 :=
  Block.pass (b := (Block.add (Block.part data39_103 2683 1412) (Block.part data39_104 0 2400))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_103 2683 1412 (by decide +kernel)) (Block.ok.part holds39_104 0 2400 (by decide +kernel)))

theorem holds38_117 : Block.ok 8 data38_117 :=
  Block.pass (b := (Block.add (Block.part data39_102 2954 1141) (Block.part data39_103 0 2683))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_102 2954 1141 (by decide +kernel)) (Block.ok.part holds39_103 0 2683 (by decide +kernel)))

theorem holds38_116 : Block.ok 8 data38_116 :=
  Block.pass (b := (Block.add (Block.part data39_101 3186 908) (Block.part data39_102 0 2954))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_101 3186 908 (by decide +kernel)) (Block.ok.part holds39_102 0 2954 (by decide +kernel)))

theorem holds38_115 : Block.ok 8 data38_115 :=
  Block.pass (b := (Block.add (Block.part data39_100 3389 706) (Block.part data39_101 0 3186))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_100 3389 706 (by decide +kernel)) (Block.ok.part holds39_101 0 3186 (by decide +kernel)))

theorem holds38_114 : Block.ok 8 data38_114 :=
  Block.pass (b := (Block.add (Block.part data39_99 3533 562) (Block.part data39_100 0 3389))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_99 3533 562 (by decide +kernel)) (Block.ok.part holds39_100 0 3389 (by decide +kernel)))

theorem holds38_113 : Block.ok 8 data38_113 :=
  Block.pass (b := (Block.add (Block.part data39_98 3844 251) (Block.part data39_99 0 3533))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_98 3844 251 (by decide +kernel)) (Block.ok.part holds39_99 0 3533 (by decide +kernel)))

theorem holds38_112 : Block.ok 8 data38_112 :=
  Block.pass (b := (Block.part data39_98 125 3719)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_98 125 3719 (by decide +kernel))

theorem holds38_111 : Block.ok 8 data38_111 :=
  Block.pass (b := (Block.add (Block.part data39_97 450 3644) (Block.part data39_98 0 125))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_97 450 3644 (by decide +kernel)) (Block.ok.part holds39_98 0 125 (by decide +kernel)))

theorem holds38_110 : Block.ok 8 data38_110 :=
  Block.pass (b := (Block.add (Block.part data39_96 757 3338) (Block.part data39_97 0 450))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_96 757 3338 (by decide +kernel)) (Block.ok.part holds39_97 0 450 (by decide +kernel)))

theorem holds38_109 : Block.ok 8 data38_109 :=
  Block.pass (b := (Block.add (Block.part data39_95 1117 2978) (Block.part data39_96 0 757))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_95 1117 2978 (by decide +kernel)) (Block.ok.part holds39_96 0 757 (by decide +kernel)))

theorem holds38_108 : Block.ok 8 data38_108 :=
  Block.pass (b := (Block.add (Block.part data39_94 1400 2694) (Block.part data39_95 0 1117))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_94 1400 2694 (by decide +kernel)) (Block.ok.part holds39_95 0 1117 (by decide +kernel)))

theorem holds38_107 : Block.ok 8 data38_107 :=
  Block.pass (b := (Block.add (Block.part data39_93 1671 2424) (Block.part data39_94 0 1400))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_93 1671 2424 (by decide +kernel)) (Block.ok.part holds39_94 0 1400 (by decide +kernel)))

theorem holds38_106 : Block.ok 8 data38_106 :=
  Block.pass (b := (Block.add (Block.part data39_92 1796 2299) (Block.part data39_93 0 1671))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_92 1796 2299 (by decide +kernel)) (Block.ok.part holds39_93 0 1671 (by decide +kernel)))

theorem holds38_105 : Block.ok 8 data38_105 :=
  Block.pass (b := (Block.add (Block.part data39_91 2031 2064) (Block.part data39_92 0 1796))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_91 2031 2064 (by decide +kernel)) (Block.ok.part holds39_92 0 1796 (by decide +kernel)))

theorem holds38_104 : Block.ok 8 data38_104 :=
  Block.pass (b := (Block.add (Block.part data39_90 2210 1884) (Block.part data39_91 0 2031))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_90 2210 1884 (by decide +kernel)) (Block.ok.part holds39_91 0 2031 (by decide +kernel)))

theorem holds38_103 : Block.ok 8 data38_103 :=
  Block.pass (b := (Block.add (Block.part data39_89 2390 1705) (Block.part data39_90 0 2210))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_89 2390 1705 (by decide +kernel)) (Block.ok.part holds39_90 0 2210 (by decide +kernel)))

theorem holds38_102 : Block.ok 8 data38_102 :=
  Block.pass (b := (Block.add (Block.part data39_88 2551 1544) (Block.part data39_89 0 2390))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_88 2551 1544 (by decide +kernel)) (Block.ok.part holds39_89 0 2390 (by decide +kernel)))

theorem holds38_101 : Block.ok 8 data38_101 :=
  Block.pass (b := (Block.add (Block.part data39_87 2779 1316) (Block.part data39_88 0 2551))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_87 2779 1316 (by decide +kernel)) (Block.ok.part holds39_88 0 2551 (by decide +kernel)))

theorem holds38_100 : Block.ok 8 data38_100 :=
  Block.pass (b := (Block.add (Block.part data39_86 3077 1017) (Block.part data39_87 0 2779))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_86 3077 1017 (by decide +kernel)) (Block.ok.part holds39_87 0 2779 (by decide +kernel)))

theorem holds38_99 : Block.ok 8 data38_99 :=
  Block.pass (b := (Block.add (Block.part data39_85 3416 679) (Block.part data39_86 0 3077))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_85 3416 679 (by decide +kernel)) (Block.ok.part holds39_86 0 3077 (by decide +kernel)))

theorem holds38_98 : Block.ok 8 data38_98 :=
  Block.pass (b := (Block.add (Block.part data39_84 3650 445) (Block.part data39_85 0 3416))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_84 3650 445 (by decide +kernel)) (Block.ok.part holds39_85 0 3416 (by decide +kernel)))

theorem holds38_97 : Block.ok 8 data38_97 :=
  Block.pass (b := (Block.add (Block.part data39_83 3841 254) (Block.part data39_84 0 3650))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_83 3841 254 (by decide +kernel)) (Block.ok.part holds39_84 0 3650 (by decide +kernel)))

theorem holds38_96 : Block.ok 8 data38_96 :=
  Block.pass (b := (Block.part data39_83 24 3817)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_83 24 3817 (by decide +kernel))

theorem holds38_95 : Block.ok 8 data38_95 :=
  Block.pass (b := (Block.add (Block.part data39_82 323 3771) (Block.part data39_83 0 24))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_82 323 3771 (by decide +kernel)) (Block.ok.part holds39_83 0 24 (by decide +kernel)))

theorem holds38_94 : Block.ok 8 data38_94 :=
  Block.pass (b := (Block.add (Block.part data39_81 765 3330) (Block.part data39_82 0 323))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_81 765 3330 (by decide +kernel)) (Block.ok.part holds39_82 0 323 (by decide +kernel)))

theorem holds38_93 : Block.ok 8 data38_93 :=
  Block.pass (b := (Block.add (Block.part data39_80 1128 2967) (Block.part data39_81 0 765))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_80 1128 2967 (by decide +kernel)) (Block.ok.part holds39_81 0 765 (by decide +kernel)))

theorem holds38_92 : Block.ok 8 data38_92 :=
  Block.pass (b := (Block.add (Block.part data39_79 1480 2615) (Block.part data39_80 0 1128))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_79 1480 2615 (by decide +kernel)) (Block.ok.part holds39_80 0 1128 (by decide +kernel)))

theorem holds38_91 : Block.ok 8 data38_91 :=
  Block.pass (b := (Block.add (Block.part data39_78 1798 2296) (Block.part data39_79 0 1480))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_78 1798 2296 (by decide +kernel)) (Block.ok.part holds39_79 0 1480 (by decide +kernel)))

theorem holds38_90 : Block.ok 8 data38_90 :=
  Block.pass (b := (Block.add (Block.part data39_77 2133 1962) (Block.part data39_78 0 1798))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_77 2133 1962 (by decide +kernel)) (Block.ok.part holds39_78 0 1798 (by decide +kernel)))

theorem holds38_89 : Block.ok 8 data38_89 :=
  Block.pass (b := (Block.add (Block.part data39_76 2484 1611) (Block.part data39_77 0 2133))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_76 2484 1611 (by decide +kernel)) (Block.ok.part holds39_77 0 2133 (by decide +kernel)))

theorem holds38_88 : Block.ok 8 data38_88 :=
  Block.pass (b := (Block.add (Block.part data39_75 2847 1248) (Block.part data39_76 0 2484))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_75 2847 1248 (by decide +kernel)) (Block.ok.part holds39_76 0 2484 (by decide +kernel)))

theorem holds38_87 : Block.ok 8 data38_87 :=
  Block.pass (b := (Block.add (Block.part data39_74 3117 977) (Block.part data39_75 0 2847))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_74 3117 977 (by decide +kernel)) (Block.ok.part holds39_75 0 2847 (by decide +kernel)))
