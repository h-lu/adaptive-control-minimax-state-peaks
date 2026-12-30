module

public import PeakReview.Proofs.Press12.Part00048

/-! Terminal root 12. The kernel checks every transition on 147,199 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds39_19 : Block.ok 12 data39_19 :=
  Block.pass (b := (Block.add (Block.part data40_14 1205 2848) (Block.part data40_15 0 525))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_14 1205 2848 (by decide +kernel)) (Block.ok.part holds40_15 0 525 (by decide +kernel)))

theorem holds39_18 : Block.ok 12 data39_18 :=
  Block.pass (b := (Block.add (Block.part data40_13 1960 2092) (Block.part data40_14 0 1205))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_13 1960 2092 (by decide +kernel)) (Block.ok.part holds40_14 0 1205 (by decide +kernel)))

theorem holds39_17 : Block.ok 12 data39_17 :=
  Block.pass (b := (Block.add (Block.part data40_12 3110 943) (Block.part data40_13 0 1960))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_12 3110 943 (by decide +kernel)) (Block.ok.part holds40_13 0 1960 (by decide +kernel)))

theorem holds39_16 : Block.ok 12 data39_16 :=
  Block.pass (b := (Block.part data40_12 47 3063)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_12 47 3063 (by decide +kernel))

theorem holds39_15 : Block.ok 12 data39_15 :=
  Block.pass (b := (Block.add (Block.part data40_11 821 3231) (Block.part data40_12 0 47))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_11 821 3231 (by decide +kernel)) (Block.ok.part holds40_12 0 47 (by decide +kernel)))

theorem holds39_14 : Block.ok 12 data39_14 :=
  Block.pass (b := (Block.add (Block.part data40_10 1655 2398) (Block.part data40_11 0 821))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_10 1655 2398 (by decide +kernel)) (Block.ok.part holds40_11 0 821 (by decide +kernel)))

theorem holds39_13 : Block.ok 12 data39_13 :=
  Block.pass (b := (Block.add (Block.part data40_9 2664 1388) (Block.part data40_10 0 1655))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_9 2664 1388 (by decide +kernel)) (Block.ok.part holds40_10 0 1655 (by decide +kernel)))

theorem holds39_12 : Block.ok 12 data39_12 :=
  Block.pass (b := (Block.add (Block.part data40_8 3694 359) (Block.part data40_9 0 2664))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_8 3694 359 (by decide +kernel)) (Block.ok.part holds40_9 0 2664 (by decide +kernel)))

theorem holds39_11 : Block.ok 12 data39_11 :=
  Block.pass (b := (Block.part data40_8 748 2946)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_8 748 2946 (by decide +kernel))

theorem holds39_10 : Block.ok 12 data39_10 :=
  Block.pass (b := (Block.add (Block.part data40_7 2036 2016) (Block.part data40_8 0 748))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_7 2036 2016 (by decide +kernel)) (Block.ok.part holds40_8 0 748 (by decide +kernel)))

theorem holds39_9 : Block.ok 12 data39_9 :=
  Block.pass (b := (Block.add (Block.part data40_6 3104 949) (Block.part data40_7 0 2036))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_6 3104 949 (by decide +kernel)) (Block.ok.part holds40_7 0 2036 (by decide +kernel)))

theorem holds39_8 : Block.ok 12 data39_8 :=
  Block.pass (b := (Block.part data40_6 147 2957)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_6 147 2957 (by decide +kernel))

theorem holds39_7 : Block.ok 12 data39_7 :=
  Block.pass (b := (Block.add (Block.part data40_5 1250 2802) (Block.part data40_6 0 147))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_5 1250 2802 (by decide +kernel)) (Block.ok.part holds40_6 0 147 (by decide +kernel)))

theorem holds39_6 : Block.ok 12 data39_6 :=
  Block.pass (b := (Block.add (Block.part data40_4 2480 1573) (Block.part data40_5 0 1250))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_4 2480 1573 (by decide +kernel)) (Block.ok.part holds40_5 0 1250 (by decide +kernel)))

theorem holds39_5 : Block.ok 12 data39_5 :=
  Block.pass (b := (Block.add (Block.part data40_3 3634 418) (Block.part data40_4 0 2480))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_3 3634 418 (by decide +kernel)) (Block.ok.part holds40_4 0 2480 (by decide +kernel)))

theorem holds39_4 : Block.ok 12 data39_4 :=
  Block.pass (b := (Block.part data40_3 757 2877)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_3 757 2877 (by decide +kernel))

theorem holds39_3 : Block.ok 12 data39_3 :=
  Block.pass (b := (Block.add (Block.part data40_2 1882 2171) (Block.part data40_3 0 757))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_2 1882 2171 (by decide +kernel)) (Block.ok.part holds40_3 0 757 (by decide +kernel)))

theorem holds39_2 : Block.ok 12 data39_2 :=
  Block.pass (b := (Block.add (Block.part data40_1 2869 1183) (Block.part data40_2 0 1882))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_1 2869 1183 (by decide +kernel)) (Block.ok.part holds40_2 0 1882 (by decide +kernel)))

theorem holds39_1 : Block.ok 12 data39_1 :=
  Block.pass (b := (Block.add (Block.part data40_0 3692 360) (Block.part data40_1 0 2869))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_0 3692 360 (by decide +kernel)) (Block.ok.part holds40_1 0 2869 (by decide +kernel)))

theorem holds39_0 : Block.ok 12 data39_0 :=
  Block.pass (b := (Block.part data40_0 0 3692)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_0 0 3692 (by decide +kernel))

theorem holds38_134 : Block.ok 12 data38_134 :=
  Block.pass (b := (Block.part data39_108 2110 1976)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_108 2110 1976 (by decide +kernel))

theorem holds38_133 : Block.ok 12 data38_133 :=
  Block.pass (b := (Block.add (Block.part data39_107 3851 235) (Block.part data39_108 0 2110))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_107 3851 235 (by decide +kernel)) (Block.ok.part holds39_108 0 2110 (by decide +kernel)))

theorem holds38_132 : Block.ok 12 data38_132 :=
  Block.pass (b := (Block.part data39_107 1328 2523)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_107 1328 2523 (by decide +kernel))

theorem holds38_131 : Block.ok 12 data38_131 :=
  Block.pass (b := (Block.add (Block.part data39_106 2852 1233) (Block.part data39_107 0 1328))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_106 2852 1233 (by decide +kernel)) (Block.ok.part holds39_107 0 1328 (by decide +kernel)))

theorem holds38_130 : Block.ok 12 data38_130 :=
  Block.pass (b := (Block.part data39_106 237 2615)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_106 237 2615 (by decide +kernel))

theorem holds38_129 : Block.ok 12 data38_129 :=
  Block.pass (b := (Block.add (Block.part data39_105 1535 2551) (Block.part data39_106 0 237))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_105 1535 2551 (by decide +kernel)) (Block.ok.part holds39_106 0 237 (by decide +kernel)))

theorem holds38_128 : Block.ok 12 data38_128 :=
  Block.pass (b := (Block.add (Block.part data39_104 2735 1351) (Block.part data39_105 0 1535))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_104 2735 1351 (by decide +kernel)) (Block.ok.part holds39_105 0 1535 (by decide +kernel)))

theorem holds38_127 : Block.ok 12 data38_127 :=
  Block.pass (b := (Block.add (Block.part data39_103 4007 78) (Block.part data39_104 0 2735))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_103 4007 78 (by decide +kernel)) (Block.ok.part holds39_104 0 2735 (by decide +kernel)))

theorem holds38_126 : Block.ok 12 data38_126 :=
  Block.pass (b := (Block.part data39_103 1056 2951)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_103 1056 2951 (by decide +kernel))

theorem holds38_125 : Block.ok 12 data38_125 :=
  Block.pass (b := (Block.add (Block.part data39_102 2216 1870) (Block.part data39_103 0 1056))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_102 2216 1870 (by decide +kernel)) (Block.ok.part holds39_103 0 1056 (by decide +kernel)))

theorem holds38_124 : Block.ok 12 data38_124 :=
  Block.pass (b := (Block.add (Block.part data39_101 3295 791) (Block.part data39_102 0 2216))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_101 3295 791 (by decide +kernel)) (Block.ok.part holds39_102 0 2216 (by decide +kernel)))

theorem holds38_123 : Block.ok 12 data38_123 :=
  Block.pass (b := (Block.part data39_101 80 3215)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_101 80 3215 (by decide +kernel))

theorem holds38_122 : Block.ok 12 data38_122 :=
  Block.pass (b := (Block.add (Block.part data39_100 890 3195) (Block.part data39_101 0 80))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_100 890 3195 (by decide +kernel)) (Block.ok.part holds39_101 0 80 (by decide +kernel)))

theorem holds38_121 : Block.ok 12 data38_121 :=
  Block.pass (b := (Block.add (Block.part data39_99 1656 2430) (Block.part data39_100 0 890))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_99 1656 2430 (by decide +kernel)) (Block.ok.part holds39_100 0 890 (by decide +kernel)))

theorem holds38_120 : Block.ok 12 data38_120 :=
  Block.pass (b := (Block.add (Block.part data39_98 2491 1594) (Block.part data39_99 0 1656))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_98 2491 1594 (by decide +kernel)) (Block.ok.part holds39_99 0 1656 (by decide +kernel)))

theorem holds38_119 : Block.ok 12 data38_119 :=
  Block.pass (b := (Block.add (Block.part data39_97 3320 766) (Block.part data39_98 0 2491))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_97 3320 766 (by decide +kernel)) (Block.ok.part holds39_98 0 2491 (by decide +kernel)))
