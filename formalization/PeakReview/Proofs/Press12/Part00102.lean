module

public import PeakReview.Proofs.Press12.Part00096

/-! Terminal root 12. The kernel checks every transition on 146,928 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds37_12 : Block.ok 12 data37_12 :=
  Block.pass (b := (Block.add (Block.part data38_12 448 3645) (Block.part data38_13 0 381))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_12 448 3645 (by decide +kernel)) (Block.ok.part holds38_13 0 381 (by decide +kernel)))

theorem holds37_11 : Block.ok 12 data37_11 :=
  Block.pass (b := (Block.add (Block.part data38_11 469 3624) (Block.part data38_12 0 448))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_11 469 3624 (by decide +kernel)) (Block.ok.part holds38_12 0 448 (by decide +kernel)))

theorem holds37_10 : Block.ok 12 data37_10 :=
  Block.pass (b := (Block.add (Block.part data38_10 507 3586) (Block.part data38_11 0 469))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_10 507 3586 (by decide +kernel)) (Block.ok.part holds38_11 0 469 (by decide +kernel)))

theorem holds37_9 : Block.ok 12 data37_9 :=
  Block.pass (b := (Block.add (Block.part data38_9 463 3630) (Block.part data38_10 0 507))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_9 463 3630 (by decide +kernel)) (Block.ok.part holds38_10 0 507 (by decide +kernel)))

theorem holds37_8 : Block.ok 12 data37_8 :=
  Block.pass (b := (Block.add (Block.part data38_8 406 3686) (Block.part data38_9 0 463))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_8 406 3686 (by decide +kernel)) (Block.ok.part holds38_9 0 463 (by decide +kernel)))

theorem holds37_7 : Block.ok 12 data37_7 :=
  Block.pass (b := (Block.add (Block.part data38_7 348 3745) (Block.part data38_8 0 406))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_7 348 3745 (by decide +kernel)) (Block.ok.part holds38_8 0 406 (by decide +kernel)))

theorem holds37_6 : Block.ok 12 data37_6 :=
  Block.pass (b := (Block.add (Block.part data38_6 311 3782) (Block.part data38_7 0 348))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_6 311 3782 (by decide +kernel)) (Block.ok.part holds38_7 0 348 (by decide +kernel)))

theorem holds37_5 : Block.ok 12 data37_5 :=
  Block.pass (b := (Block.add (Block.part data38_5 200 3893) (Block.part data38_6 0 311))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_5 200 3893 (by decide +kernel)) (Block.ok.part holds38_6 0 311 (by decide +kernel)))

theorem holds37_4 : Block.ok 12 data37_4 :=
  Block.pass (b := (Block.add (Block.part data38_4 60 4033) (Block.part data38_5 0 200))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_4 60 4033 (by decide +kernel)) (Block.ok.part holds38_5 0 200 (by decide +kernel)))

theorem holds37_3 : Block.ok 12 data37_3 :=
  Block.pass (b := (Block.add (Block.part data38_2 4056 37) (Block.add data38_3 (Block.part data38_4 0 60)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_2 4056 37 (by decide +kernel)) (Block.ok.add holds38_3 (Block.ok.part holds38_4 0 60 (by decide +kernel))))

theorem holds37_2 : Block.ok 12 data37_2 :=
  Block.pass (b := (Block.add (Block.part data38_1 3987 106) (Block.part data38_2 0 4056))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_1 3987 106 (by decide +kernel)) (Block.ok.part holds38_2 0 4056 (by decide +kernel)))

theorem holds37_1 : Block.ok 12 data37_1 :=
  Block.pass (b := (Block.add (Block.part data38_0 4051 41) (Block.part data38_1 0 3987))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_0 4051 41 (by decide +kernel)) (Block.ok.part holds38_1 0 3987 (by decide +kernel)))

theorem holds37_0 : Block.ok 12 data37_0 :=
  Block.pass (b := (Block.part data38_0 0 4051)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_0 0 4051 (by decide +kernel))

theorem holds36_137 : Block.ok 12 data36_137 :=
  Block.pass (b := (Block.part data37_145 590 3506)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_145 590 3506 (by decide +kernel))

theorem holds36_136 : Block.ok 12 data36_136 :=
  Block.pass (b := (Block.add (Block.part data37_144 1071 3025) (Block.part data37_145 0 590))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_144 1071 3025 (by decide +kernel)) (Block.ok.part holds37_145 0 590 (by decide +kernel)))

theorem holds36_135 : Block.ok 12 data36_135 :=
  Block.pass (b := (Block.add (Block.part data37_143 1507 2589) (Block.part data37_144 0 1071))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_143 1507 2589 (by decide +kernel)) (Block.ok.part holds37_144 0 1071 (by decide +kernel)))

theorem holds36_134 : Block.ok 12 data36_134 :=
  Block.pass (b := (Block.add (Block.part data37_142 1761 2335) (Block.part data37_143 0 1507))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_142 1761 2335 (by decide +kernel)) (Block.ok.part holds37_143 0 1507 (by decide +kernel)))

theorem holds36_133 : Block.ok 12 data36_133 :=
  Block.pass (b := (Block.add (Block.part data37_141 1791 2305) (Block.part data37_142 0 1761))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_141 1791 2305 (by decide +kernel)) (Block.ok.part holds37_142 0 1761 (by decide +kernel)))

theorem holds36_132 : Block.ok 12 data36_132 :=
  Block.pass (b := (Block.add (Block.part data37_140 1752 2344) (Block.part data37_141 0 1791))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_140 1752 2344 (by decide +kernel)) (Block.ok.part holds37_141 0 1791 (by decide +kernel)))

theorem holds36_131 : Block.ok 12 data36_131 :=
  Block.pass (b := (Block.add (Block.part data37_139 1681 2415) (Block.part data37_140 0 1752))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_139 1681 2415 (by decide +kernel)) (Block.ok.part holds37_140 0 1752 (by decide +kernel)))

theorem holds36_130 : Block.ok 12 data36_130 :=
  Block.pass (b := (Block.add (Block.part data37_138 1590 2506) (Block.part data37_139 0 1681))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_138 1590 2506 (by decide +kernel)) (Block.ok.part holds37_139 0 1681 (by decide +kernel)))

theorem holds36_129 : Block.ok 12 data36_129 :=
  Block.pass (b := (Block.add (Block.part data37_137 1586 2510) (Block.part data37_138 0 1590))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_137 1586 2510 (by decide +kernel)) (Block.ok.part holds37_138 0 1590 (by decide +kernel)))

theorem holds36_128 : Block.ok 12 data36_128 :=
  Block.pass (b := (Block.add (Block.part data37_136 1559 2537) (Block.part data37_137 0 1586))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_136 1559 2537 (by decide +kernel)) (Block.ok.part holds37_137 0 1586 (by decide +kernel)))

theorem holds36_127 : Block.ok 12 data36_127 :=
  Block.pass (b := (Block.add (Block.part data37_135 1599 2497) (Block.part data37_136 0 1559))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_135 1599 2497 (by decide +kernel)) (Block.ok.part holds37_136 0 1559 (by decide +kernel)))

theorem holds36_126 : Block.ok 12 data36_126 :=
  Block.pass (b := (Block.add (Block.part data37_134 1648 2448) (Block.part data37_135 0 1599))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_134 1648 2448 (by decide +kernel)) (Block.ok.part holds37_135 0 1599 (by decide +kernel)))

theorem holds36_125 : Block.ok 12 data36_125 :=
  Block.pass (b := (Block.add (Block.part data37_133 1682 2414) (Block.part data37_134 0 1648))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_133 1682 2414 (by decide +kernel)) (Block.ok.part holds37_134 0 1648 (by decide +kernel)))

theorem holds36_124 : Block.ok 12 data36_124 :=
  Block.pass (b := (Block.add (Block.part data37_132 1740 2356) (Block.part data37_133 0 1682))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_132 1740 2356 (by decide +kernel)) (Block.ok.part holds37_133 0 1682 (by decide +kernel)))

theorem holds36_123 : Block.ok 12 data36_123 :=
  Block.pass (b := (Block.add (Block.part data37_131 1765 2331) (Block.part data37_132 0 1740))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_131 1765 2331 (by decide +kernel)) (Block.ok.part holds37_132 0 1740 (by decide +kernel)))

theorem holds36_122 : Block.ok 12 data36_122 :=
  Block.pass (b := (Block.add (Block.part data37_130 1672 2424) (Block.part data37_131 0 1765))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_130 1672 2424 (by decide +kernel)) (Block.ok.part holds37_131 0 1765 (by decide +kernel)))

theorem holds36_121 : Block.ok 12 data36_121 :=
  Block.pass (b := (Block.add (Block.part data37_129 1534 2561) (Block.part data37_130 0 1672))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_129 1534 2561 (by decide +kernel)) (Block.ok.part holds37_130 0 1672 (by decide +kernel)))

theorem holds36_120 : Block.ok 12 data36_120 :=
  Block.pass (b := (Block.add (Block.part data37_128 1197 2899) (Block.part data37_129 0 1534))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_128 1197 2899 (by decide +kernel)) (Block.ok.part holds37_129 0 1534 (by decide +kernel)))

theorem holds36_119 : Block.ok 12 data36_119 :=
  Block.pass (b := (Block.add (Block.part data37_127 943 3153) (Block.part data37_128 0 1197))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_127 943 3153 (by decide +kernel)) (Block.ok.part holds37_128 0 1197 (by decide +kernel)))

theorem holds36_118 : Block.ok 12 data36_118 :=
  Block.pass (b := (Block.add (Block.part data37_126 693 3403) (Block.part data37_127 0 943))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_126 693 3403 (by decide +kernel)) (Block.ok.part holds37_127 0 943 (by decide +kernel)))

theorem holds36_117 : Block.ok 12 data36_117 :=
  Block.pass (b := (Block.add (Block.part data37_125 446 3650) (Block.part data37_126 0 693))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_125 446 3650 (by decide +kernel)) (Block.ok.part holds37_126 0 693 (by decide +kernel)))

theorem holds36_116 : Block.ok 12 data36_116 :=
  Block.pass (b := (Block.add (Block.part data37_124 170 3926) (Block.part data37_125 0 446))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_124 170 3926 (by decide +kernel)) (Block.ok.part holds37_125 0 446 (by decide +kernel)))

theorem holds36_115 : Block.ok 12 data36_115 :=
  Block.pass (b := (Block.add (Block.part data37_122 3812 284) (Block.add data37_123 (Block.part data37_124 0 170)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_122 3812 284 (by decide +kernel)) (Block.ok.add holds37_123 (Block.ok.part holds37_124 0 170 (by decide +kernel))))
