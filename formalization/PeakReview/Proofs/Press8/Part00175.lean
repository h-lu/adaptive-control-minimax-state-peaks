module

public import PeakReview.Proofs.Press8.Part00169

/-! Terminal root 8. The kernel checks every transition on 146,469 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds36_18 : Block.ok 8 data36_18 :=
  Block.pass (b := (Block.add (Block.part data37_19 2002 2092) (Block.part data37_20 0 2467))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_19 2002 2092 (by decide +kernel)) (Block.ok.part holds37_20 0 2467 (by decide +kernel)))

theorem holds36_17 : Block.ok 8 data36_17 :=
  Block.pass (b := (Block.add (Block.part data37_18 1592 2502) (Block.part data37_19 0 2002))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_18 1592 2502 (by decide +kernel)) (Block.ok.part holds37_19 0 2002 (by decide +kernel)))

theorem holds36_16 : Block.ok 8 data36_16 :=
  Block.pass (b := (Block.add (Block.part data37_17 1104 2990) (Block.part data37_18 0 1592))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_17 1104 2990 (by decide +kernel)) (Block.ok.part holds37_18 0 1592 (by decide +kernel)))

theorem holds36_15 : Block.ok 8 data36_15 :=
  Block.pass (b := (Block.add (Block.part data37_16 566 3528) (Block.part data37_17 0 1104))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_16 566 3528 (by decide +kernel)) (Block.ok.part holds37_17 0 1104 (by decide +kernel)))

theorem holds36_14 : Block.ok 8 data36_14 :=
  Block.pass (b := (Block.add (Block.part data37_15 209 3885) (Block.part data37_16 0 566))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_15 209 3885 (by decide +kernel)) (Block.ok.part holds37_16 0 566 (by decide +kernel)))

theorem holds36_13 : Block.ok 8 data36_13 :=
  Block.pass (b := (Block.add (Block.part data37_13 3944 150) (Block.add data37_14 (Block.part data37_15 0 209)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_13 3944 150 (by decide +kernel)) (Block.ok.add holds37_14 (Block.ok.part holds37_15 0 209 (by decide +kernel))))

theorem holds36_12 : Block.ok 8 data36_12 :=
  Block.pass (b := (Block.add (Block.part data37_12 3743 351) (Block.part data37_13 0 3944))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_12 3743 351 (by decide +kernel)) (Block.ok.part holds37_13 0 3944 (by decide +kernel)))

theorem holds36_11 : Block.ok 8 data36_11 :=
  Block.pass (b := (Block.add (Block.part data37_11 3561 533) (Block.part data37_12 0 3743))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_11 3561 533 (by decide +kernel)) (Block.ok.part holds37_12 0 3743 (by decide +kernel)))

theorem holds36_10 : Block.ok 8 data36_10 :=
  Block.pass (b := (Block.add (Block.part data37_10 3270 824) (Block.part data37_11 0 3561))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_10 3270 824 (by decide +kernel)) (Block.ok.part holds37_11 0 3561 (by decide +kernel)))

theorem holds36_9 : Block.ok 8 data36_9 :=
  Block.pass (b := (Block.add (Block.part data37_9 3067 1027) (Block.part data37_10 0 3270))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_9 3067 1027 (by decide +kernel)) (Block.ok.part holds37_10 0 3270 (by decide +kernel)))

theorem holds36_8 : Block.ok 8 data36_8 :=
  Block.pass (b := (Block.add (Block.part data37_8 2768 1326) (Block.part data37_9 0 3067))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_8 2768 1326 (by decide +kernel)) (Block.ok.part holds37_9 0 3067 (by decide +kernel)))

theorem holds36_7 : Block.ok 8 data36_7 :=
  Block.pass (b := (Block.add (Block.part data37_7 2521 1572) (Block.part data37_8 0 2768))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_7 2521 1572 (by decide +kernel)) (Block.ok.part holds37_8 0 2768 (by decide +kernel)))

theorem holds36_6 : Block.ok 8 data36_6 :=
  Block.pass (b := (Block.add (Block.part data37_6 2266 1828) (Block.part data37_7 0 2521))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_6 2266 1828 (by decide +kernel)) (Block.ok.part holds37_7 0 2521 (by decide +kernel)))

theorem holds36_5 : Block.ok 8 data36_5 :=
  Block.pass (b := (Block.add (Block.part data37_5 2053 2041) (Block.part data37_6 0 2266))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_5 2053 2041 (by decide +kernel)) (Block.ok.part holds37_6 0 2266 (by decide +kernel)))

theorem holds36_4 : Block.ok 8 data36_4 :=
  Block.pass (b := (Block.add (Block.part data37_4 1781 2313) (Block.part data37_5 0 2053))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_4 1781 2313 (by decide +kernel)) (Block.ok.part holds37_5 0 2053 (by decide +kernel)))

theorem holds36_3 : Block.ok 8 data36_3 :=
  Block.pass (b := (Block.add (Block.part data37_3 1472 2622) (Block.part data37_4 0 1781))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_3 1472 2622 (by decide +kernel)) (Block.ok.part holds37_4 0 1781 (by decide +kernel)))

theorem holds36_2 : Block.ok 8 data36_2 :=
  Block.pass (b := (Block.add (Block.part data37_2 1120 2974) (Block.part data37_3 0 1472))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_2 1120 2974 (by decide +kernel)) (Block.ok.part holds37_3 0 1472 (by decide +kernel)))

theorem holds36_1 : Block.ok 8 data36_1 :=
  Block.pass (b := (Block.add (Block.part data37_1 612 3482) (Block.part data37_2 0 1120))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_1 612 3482 (by decide +kernel)) (Block.ok.part holds37_2 0 1120 (by decide +kernel)))

theorem holds36_0 : Block.ok 8 data36_0 :=
  Block.pass (b := (Block.add data37_0 (Block.part data37_1 0 612))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add holds37_0 (Block.ok.part holds37_1 0 612 (by decide +kernel)))

theorem holds35_115 : Block.ok 8 data35_115 :=
  Block.pass (b := (Block.add (Block.part data36_134 3468 600) data36_135)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_134 3468 600 (by decide +kernel)) holds36_135)

theorem holds35_114 : Block.ok 8 data35_114 :=
  Block.pass (b := (Block.add (Block.part data36_133 2707 1361) (Block.part data36_134 0 3468))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_133 2707 1361 (by decide +kernel)) (Block.ok.part holds36_134 0 3468 (by decide +kernel)))

theorem holds35_113 : Block.ok 8 data35_113 :=
  Block.pass (b := (Block.add (Block.part data36_132 1813 2255) (Block.part data36_133 0 2707))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_132 1813 2255 (by decide +kernel)) (Block.ok.part holds36_133 0 2707 (by decide +kernel)))

theorem holds35_112 : Block.ok 8 data35_112 :=
  Block.pass (b := (Block.add (Block.part data36_131 1005 3064) (Block.part data36_132 0 1813))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_131 1005 3064 (by decide +kernel)) (Block.ok.part holds36_132 0 1813 (by decide +kernel)))

theorem holds35_111 : Block.ok 8 data35_111 :=
  Block.pass (b := (Block.add (Block.part data36_130 266 3802) (Block.part data36_131 0 1005))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_130 266 3802 (by decide +kernel)) (Block.ok.part holds36_131 0 1005 (by decide +kernel)))

theorem holds35_110 : Block.ok 8 data35_110 :=
  Block.pass (b := (Block.add (Block.part data36_128 3579 489) (Block.add data36_129 (Block.part data36_130 0 266)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_128 3579 489 (by decide +kernel)) (Block.ok.add holds36_129 (Block.ok.part holds36_130 0 266 (by decide +kernel))))

theorem holds35_109 : Block.ok 8 data35_109 :=
  Block.pass (b := (Block.add (Block.part data36_127 2769 1300) (Block.part data36_128 0 3579))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_127 2769 1300 (by decide +kernel)) (Block.ok.part holds36_128 0 3579 (by decide +kernel)))

theorem holds35_108 : Block.ok 8 data35_108 :=
  Block.pass (b := (Block.add (Block.part data36_126 1868 2200) (Block.part data36_127 0 2769))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_126 1868 2200 (by decide +kernel)) (Block.ok.part holds36_127 0 2769 (by decide +kernel)))

theorem holds35_107 : Block.ok 8 data35_107 :=
  Block.pass (b := (Block.add (Block.part data36_125 822 3246) (Block.part data36_126 0 1868))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_125 822 3246 (by decide +kernel)) (Block.ok.part holds36_126 0 1868 (by decide +kernel)))

theorem holds35_106 : Block.ok 8 data35_106 :=
  Block.pass (b := (Block.add (Block.part data36_123 3875 194) (Block.add data36_124 (Block.part data36_125 0 822)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_123 3875 194 (by decide +kernel)) (Block.ok.add holds36_124 (Block.ok.part holds36_125 0 822 (by decide +kernel))))

theorem holds35_105 : Block.ok 8 data35_105 :=
  Block.pass (b := (Block.add (Block.part data36_122 3098 970) (Block.part data36_123 0 3875))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_122 3098 970 (by decide +kernel)) (Block.ok.part holds36_123 0 3875 (by decide +kernel)))

theorem holds35_104 : Block.ok 8 data35_104 :=
  Block.pass (b := (Block.add (Block.part data36_121 2443 1625) (Block.part data36_122 0 3098))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_121 2443 1625 (by decide +kernel)) (Block.ok.part holds36_122 0 3098 (by decide +kernel)))

theorem holds35_103 : Block.ok 8 data35_103 :=
  Block.pass (b := (Block.add (Block.part data36_120 1613 2455) (Block.part data36_121 0 2443))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_120 1613 2455 (by decide +kernel)) (Block.ok.part holds36_121 0 2443 (by decide +kernel)))

theorem holds35_102 : Block.ok 8 data35_102 :=
  Block.pass (b := (Block.add (Block.part data36_119 707 3361) (Block.part data36_120 0 1613))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_119 707 3361 (by decide +kernel)) (Block.ok.part holds36_120 0 1613 (by decide +kernel)))

theorem holds35_101 : Block.ok 8 data35_101 :=
  Block.pass (b := (Block.add (Block.part data36_117 3852 216) (Block.add data36_118 (Block.part data36_119 0 707)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_117 3852 216 (by decide +kernel)) (Block.ok.add holds36_118 (Block.ok.part holds36_119 0 707 (by decide +kernel))))

theorem holds35_100 : Block.ok 8 data35_100 :=
  Block.pass (b := (Block.add (Block.part data36_116 2954 1114) (Block.part data36_117 0 3852))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_116 2954 1114 (by decide +kernel)) (Block.ok.part holds36_117 0 3852 (by decide +kernel)))

theorem holds35_99 : Block.ok 8 data35_99 :=
  Block.pass (b := (Block.add (Block.part data36_115 2136 1932) (Block.part data36_116 0 2954))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_115 2136 1932 (by decide +kernel)) (Block.ok.part holds36_116 0 2954 (by decide +kernel)))
