module

public import PeakReview.Proofs.Press12.Part00102

/-! Terminal root 12. The kernel checks every transition on 146,631 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds36_114 : Block.ok 12 data36_114 :=
  Block.pass (b := (Block.add (Block.part data37_121 3434 662) (Block.part data37_122 0 3812))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_121 3434 662 (by decide +kernel)) (Block.ok.part holds37_122 0 3812 (by decide +kernel)))

theorem holds36_113 : Block.ok 12 data36_113 :=
  Block.pass (b := (Block.add (Block.part data37_120 3043 1053) (Block.part data37_121 0 3434))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_120 3043 1053 (by decide +kernel)) (Block.ok.part holds37_121 0 3434 (by decide +kernel)))

theorem holds36_112 : Block.ok 12 data36_112 :=
  Block.pass (b := (Block.add (Block.part data37_119 2800 1296) (Block.part data37_120 0 3043))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_119 2800 1296 (by decide +kernel)) (Block.ok.part holds37_120 0 3043 (by decide +kernel)))

theorem holds36_111 : Block.ok 12 data36_111 :=
  Block.pass (b := (Block.add (Block.part data37_118 2495 1601) (Block.part data37_119 0 2800))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_118 2495 1601 (by decide +kernel)) (Block.ok.part holds37_119 0 2800 (by decide +kernel)))

theorem holds36_110 : Block.ok 12 data36_110 :=
  Block.pass (b := (Block.add (Block.part data37_117 2004 2092) (Block.part data37_118 0 2495))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_117 2004 2092 (by decide +kernel)) (Block.ok.part holds37_118 0 2495 (by decide +kernel)))

theorem holds36_109 : Block.ok 12 data36_109 :=
  Block.pass (b := (Block.add (Block.part data37_116 1570 2526) (Block.part data37_117 0 2004))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_116 1570 2526 (by decide +kernel)) (Block.ok.part holds37_117 0 2004 (by decide +kernel)))

theorem holds36_108 : Block.ok 12 data36_108 :=
  Block.pass (b := (Block.add (Block.part data37_115 1174 2922) (Block.part data37_116 0 1570))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_115 1174 2922 (by decide +kernel)) (Block.ok.part holds37_116 0 1570 (by decide +kernel)))

theorem holds36_107 : Block.ok 12 data36_107 :=
  Block.pass (b := (Block.add (Block.part data37_114 850 3246) (Block.part data37_115 0 1174))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_114 850 3246 (by decide +kernel)) (Block.ok.part holds37_115 0 1174 (by decide +kernel)))

theorem holds36_106 : Block.ok 12 data36_106 :=
  Block.pass (b := (Block.add (Block.part data37_113 548 3547) (Block.part data37_114 0 850))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_113 548 3547 (by decide +kernel)) (Block.ok.part holds37_114 0 850 (by decide +kernel)))

theorem holds36_105 : Block.ok 12 data36_105 :=
  Block.pass (b := (Block.add (Block.part data37_112 273 3823) (Block.part data37_113 0 548))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_112 273 3823 (by decide +kernel)) (Block.ok.part holds37_113 0 548 (by decide +kernel)))

theorem holds36_104 : Block.ok 12 data36_104 :=
  Block.pass (b := (Block.add (Block.part data37_110 4016 80) (Block.add data37_111 (Block.part data37_112 0 273)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_110 4016 80 (by decide +kernel)) (Block.ok.add holds37_111 (Block.ok.part holds37_112 0 273 (by decide +kernel))))

theorem holds36_103 : Block.ok 12 data36_103 :=
  Block.pass (b := (Block.add (Block.part data37_109 3637 459) (Block.part data37_110 0 4016))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_109 3637 459 (by decide +kernel)) (Block.ok.part holds37_110 0 4016 (by decide +kernel)))

theorem holds36_102 : Block.ok 12 data36_102 :=
  Block.pass (b := (Block.add (Block.part data37_108 3380 716) (Block.part data37_109 0 3637))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_108 3380 716 (by decide +kernel)) (Block.ok.part holds37_109 0 3637 (by decide +kernel)))

theorem holds36_101 : Block.ok 12 data36_101 :=
  Block.pass (b := (Block.add (Block.part data37_107 3168 928) (Block.part data37_108 0 3380))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_107 3168 928 (by decide +kernel)) (Block.ok.part holds37_108 0 3380 (by decide +kernel)))

theorem holds36_100 : Block.ok 12 data36_100 :=
  Block.pass (b := (Block.add (Block.part data37_106 2897 1199) (Block.part data37_107 0 3168))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_106 2897 1199 (by decide +kernel)) (Block.ok.part holds37_107 0 3168 (by decide +kernel)))

theorem holds36_99 : Block.ok 12 data36_99 :=
  Block.pass (b := (Block.add (Block.part data37_105 2754 1342) (Block.part data37_106 0 2897))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_105 2754 1342 (by decide +kernel)) (Block.ok.part holds37_106 0 2897 (by decide +kernel)))

theorem holds36_98 : Block.ok 12 data36_98 :=
  Block.pass (b := (Block.add (Block.part data37_104 2507 1589) (Block.part data37_105 0 2754))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_104 2507 1589 (by decide +kernel)) (Block.ok.part holds37_105 0 2754 (by decide +kernel)))

theorem holds36_97 : Block.ok 12 data36_97 :=
  Block.pass (b := (Block.add (Block.part data37_103 2245 1851) (Block.part data37_104 0 2507))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_103 2245 1851 (by decide +kernel)) (Block.ok.part holds37_104 0 2507 (by decide +kernel)))

theorem holds36_96 : Block.ok 12 data36_96 :=
  Block.pass (b := (Block.add (Block.part data37_102 1734 2362) (Block.part data37_103 0 2245))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_102 1734 2362 (by decide +kernel)) (Block.ok.part holds37_103 0 2245 (by decide +kernel)))

theorem holds36_95 : Block.ok 12 data36_95 :=
  Block.pass (b := (Block.add (Block.part data37_101 1291 2805) (Block.part data37_102 0 1734))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_101 1291 2805 (by decide +kernel)) (Block.ok.part holds37_102 0 1734 (by decide +kernel)))

theorem holds36_94 : Block.ok 12 data36_94 :=
  Block.pass (b := (Block.add (Block.part data37_100 813 3283) (Block.part data37_101 0 1291))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_100 813 3283 (by decide +kernel)) (Block.ok.part holds37_101 0 1291 (by decide +kernel)))

theorem holds36_93 : Block.ok 12 data36_93 :=
  Block.pass (b := (Block.add (Block.part data37_99 246 3850) (Block.part data37_100 0 813))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_99 246 3850 (by decide +kernel)) (Block.ok.part holds37_100 0 813 (by decide +kernel)))

theorem holds36_92 : Block.ok 12 data36_92 :=
  Block.pass (b := (Block.add (Block.part data37_97 3774 321) (Block.add data37_98 (Block.part data37_99 0 246)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_97 3774 321 (by decide +kernel)) (Block.ok.add holds37_98 (Block.ok.part holds37_99 0 246 (by decide +kernel))))

theorem holds36_91 : Block.ok 12 data36_91 :=
  Block.pass (b := (Block.add (Block.part data37_96 3234 862) (Block.part data37_97 0 3774))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_96 3234 862 (by decide +kernel)) (Block.ok.part holds37_97 0 3774 (by decide +kernel)))

theorem holds36_90 : Block.ok 12 data36_90 :=
  Block.pass (b := (Block.add (Block.part data37_95 2872 1224) (Block.part data37_96 0 3234))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_95 2872 1224 (by decide +kernel)) (Block.ok.part holds37_96 0 3234 (by decide +kernel)))

theorem holds36_89 : Block.ok 12 data36_89 :=
  Block.pass (b := (Block.add (Block.part data37_94 2533 1563) (Block.part data37_95 0 2872))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_94 2533 1563 (by decide +kernel)) (Block.ok.part holds37_95 0 2872 (by decide +kernel)))

theorem holds36_88 : Block.ok 12 data36_88 :=
  Block.pass (b := (Block.add (Block.part data37_93 2219 1877) (Block.part data37_94 0 2533))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_93 2219 1877 (by decide +kernel)) (Block.ok.part holds37_94 0 2533 (by decide +kernel)))

theorem holds36_87 : Block.ok 12 data36_87 :=
  Block.pass (b := (Block.add (Block.part data37_92 2131 1965) (Block.part data37_93 0 2219))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_92 2131 1965 (by decide +kernel)) (Block.ok.part holds37_93 0 2219 (by decide +kernel)))

theorem holds36_86 : Block.ok 12 data36_86 :=
  Block.pass (b := (Block.add (Block.part data37_91 2161 1935) (Block.part data37_92 0 2131))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_91 2161 1935 (by decide +kernel)) (Block.ok.part holds37_92 0 2131 (by decide +kernel)))

theorem holds36_85 : Block.ok 12 data36_85 :=
  Block.pass (b := (Block.add (Block.part data37_90 2089 2007) (Block.part data37_91 0 2161))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_90 2089 2007 (by decide +kernel)) (Block.ok.part holds37_91 0 2161 (by decide +kernel)))

theorem holds36_84 : Block.ok 12 data36_84 :=
  Block.pass (b := (Block.add (Block.part data37_89 1970 2126) (Block.part data37_90 0 2089))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_89 1970 2126 (by decide +kernel)) (Block.ok.part holds37_90 0 2089 (by decide +kernel)))

theorem holds36_83 : Block.ok 12 data36_83 :=
  Block.pass (b := (Block.add (Block.part data37_88 1729 2367) (Block.part data37_89 0 1970))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_88 1729 2367 (by decide +kernel)) (Block.ok.part holds37_89 0 1970 (by decide +kernel)))

theorem holds36_82 : Block.ok 12 data36_82 :=
  Block.pass (b := (Block.add (Block.part data37_87 1615 2481) (Block.part data37_88 0 1729))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_87 1615 2481 (by decide +kernel)) (Block.ok.part holds37_88 0 1729 (by decide +kernel)))

theorem holds36_81 : Block.ok 12 data36_81 :=
  Block.pass (b := (Block.add (Block.part data37_86 1437 2659) (Block.part data37_87 0 1615))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_86 1437 2659 (by decide +kernel)) (Block.ok.part holds37_87 0 1615 (by decide +kernel)))

theorem holds36_80 : Block.ok 12 data36_80 :=
  Block.pass (b := (Block.add (Block.part data37_85 1212 2884) (Block.part data37_86 0 1437))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_85 1212 2884 (by decide +kernel)) (Block.ok.part holds37_86 0 1437 (by decide +kernel)))

theorem holds36_79 : Block.ok 12 data36_79 :=
  Block.pass (b := (Block.add (Block.part data37_84 1089 3007) (Block.part data37_85 0 1212))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_84 1089 3007 (by decide +kernel)) (Block.ok.part holds37_85 0 1212 (by decide +kernel)))
