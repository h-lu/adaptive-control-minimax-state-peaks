module

public import PeakReview.Proofs.Edge20S014S003.Part00006

/-! Terminal root 20. The kernel checks every transition on 164,281 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds3_8 : Block.ok 20 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_7 3294 443) (Block.part data4_8 0 3644))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 3294 443 (by decide +kernel)) (Block.ok.part holds4_8 0 3644 (by decide +kernel)))

theorem holds3_7 : Block.ok 20 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_6 2959 778) (Block.part data4_7 0 3294))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 2959 778 (by decide +kernel)) (Block.ok.part holds4_7 0 3294 (by decide +kernel)))

theorem holds3_6 : Block.ok 20 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_5 2888 849) (Block.part data4_6 0 2959))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 2888 849 (by decide +kernel)) (Block.ok.part holds4_6 0 2959 (by decide +kernel)))

theorem holds3_5 : Block.ok 20 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_4 2951 786) (Block.part data4_5 0 2888))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2951 786 (by decide +kernel)) (Block.ok.part holds4_5 0 2888 (by decide +kernel)))

theorem holds3_4 : Block.ok 20 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 2936 801) (Block.part data4_4 0 2951))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2936 801 (by decide +kernel)) (Block.ok.part holds4_4 0 2951 (by decide +kernel)))

theorem holds3_3 : Block.ok 20 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 2983 754) (Block.part data4_3 0 2936))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2983 754 (by decide +kernel)) (Block.ok.part holds4_3 0 2936 (by decide +kernel)))

theorem holds3_2 : Block.ok 20 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 3114 623) (Block.part data4_2 0 2983))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3114 623 (by decide +kernel)) (Block.ok.part holds4_2 0 2983 (by decide +kernel)))

theorem holds3_1 : Block.ok 20 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3197 540) (Block.part data4_1 0 3114))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3197 540 (by decide +kernel)) (Block.ok.part holds4_1 0 3114 (by decide +kernel)))

theorem holds3_0 : Block.ok 20 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3197)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3197 (by decide +kernel))

theorem holds2_10 : Block.ok 20 data2_10 :=
  Block.pass (b := (Block.part data3_9 150 3737)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_9 150 3737 (by decide +kernel))

theorem holds2_9 : Block.ok 20 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_8 335 3551) (Block.part data3_9 0 150))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 335 3551 (by decide +kernel)) (Block.ok.part holds3_9 0 150 (by decide +kernel)))

theorem holds2_8 : Block.ok 20 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_7 679 3208) (Block.part data3_8 0 335))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 679 3208 (by decide +kernel)) (Block.ok.part holds3_8 0 335 (by decide +kernel)))

theorem holds2_7 : Block.ok 20 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_6 1060 2826) (Block.part data3_7 0 679))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 1060 2826 (by decide +kernel)) (Block.ok.part holds3_7 0 679 (by decide +kernel)))

theorem holds2_6 : Block.ok 20 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_5 1336 2551) (Block.part data3_6 0 1060))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1336 2551 (by decide +kernel)) (Block.ok.part holds3_6 0 1060 (by decide +kernel)))

theorem holds2_5 : Block.ok 20 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 1584 2302) (Block.part data3_5 0 1336))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1584 2302 (by decide +kernel)) (Block.ok.part holds3_5 0 1336 (by decide +kernel)))

theorem holds2_4 : Block.ok 20 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 1692 2195) (Block.part data3_4 0 1584))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1692 2195 (by decide +kernel)) (Block.ok.part holds3_4 0 1584 (by decide +kernel)))

theorem holds2_3 : Block.ok 20 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 2067 1819) (Block.part data3_3 0 1692))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2067 1819 (by decide +kernel)) (Block.ok.part holds3_3 0 1692 (by decide +kernel)))

theorem holds2_2 : Block.ok 20 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 2568 1319) (Block.part data3_2 0 2067))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 2568 1319 (by decide +kernel)) (Block.ok.part holds3_2 0 2067 (by decide +kernel)))

theorem holds2_1 : Block.ok 20 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 3186 700) (Block.part data3_1 0 2568))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3186 700 (by decide +kernel)) (Block.ok.part holds3_1 0 2568 (by decide +kernel)))

theorem holds2_0 : Block.ok 20 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 3186)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 3186 (by decide +kernel))

theorem holds1_10 : Block.ok 20 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_9 3552 244) data2_10)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 3552 244 (by decide +kernel)) holds2_10)

theorem holds1_9 : Block.ok 20 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_8 3481 315) (Block.part data2_9 0 3552))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 3481 315 (by decide +kernel)) (Block.ok.part holds2_9 0 3552 (by decide +kernel)))

theorem holds1_8 : Block.ok 20 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 3534 262) (Block.part data2_8 0 3481))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 3534 262 (by decide +kernel)) (Block.ok.part holds2_8 0 3481 (by decide +kernel)))

theorem holds1_7 : Block.ok 20 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 3696 100) (Block.part data2_7 0 3534))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 3696 100 (by decide +kernel)) (Block.ok.part holds2_7 0 3534 (by decide +kernel)))

theorem holds1_6 : Block.ok 20 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 3697 98) (Block.part data2_6 0 3696))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 3697 98 (by decide +kernel)) (Block.ok.part holds2_6 0 3696 (by decide +kernel)))

theorem holds1_5 : Block.ok 20 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 3567 229) (Block.part data2_5 0 3697))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 3567 229 (by decide +kernel)) (Block.ok.part holds2_5 0 3697 (by decide +kernel)))

theorem holds1_4 : Block.ok 20 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 3388 408) (Block.part data2_4 0 3567))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 3388 408 (by decide +kernel)) (Block.ok.part holds2_4 0 3567 (by decide +kernel)))

theorem holds1_3 : Block.ok 20 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 3304 492) (Block.part data2_3 0 3388))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 3304 492 (by decide +kernel)) (Block.ok.part holds2_3 0 3388 (by decide +kernel)))

theorem holds1_2 : Block.ok 20 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 3330 466) (Block.part data2_2 0 3304))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3330 466 (by decide +kernel)) (Block.ok.part holds2_2 0 3304 (by decide +kernel)))

theorem holds1_1 : Block.ok 20 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3521 274) (Block.part data2_1 0 3330))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3521 274 (by decide +kernel)) (Block.ok.part holds2_1 0 3330 (by decide +kernel)))

theorem holds1_0 : Block.ok 20 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3521)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3521 (by decide +kernel))

theorem holds0_11 : Block.ok 20 data0_11 :=
  Block.pass (b := (Block.part data1_10 61 3898)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_10 61 3898 (by decide +kernel))

theorem holds0_10 : Block.ok 20 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_9 128 3831) (Block.part data1_10 0 61))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 128 3831 (by decide +kernel)) (Block.ok.part holds1_10 0 61 (by decide +kernel)))

theorem holds0_9 : Block.ok 20 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_8 488 3471) (Block.part data1_9 0 128))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 488 3471 (by decide +kernel)) (Block.ok.part holds1_9 0 128 (by decide +kernel)))

theorem holds0_8 : Block.ok 20 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_7 815 3144) (Block.part data1_8 0 488))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 815 3144 (by decide +kernel)) (Block.ok.part holds1_8 0 488 (by decide +kernel)))

theorem holds0_7 : Block.ok 20 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_6 1122 2837) (Block.part data1_7 0 815))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1122 2837 (by decide +kernel)) (Block.ok.part holds1_7 0 815 (by decide +kernel)))

theorem holds0_6 : Block.ok 20 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 1419 2540) (Block.part data1_6 0 1122))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1419 2540 (by decide +kernel)) (Block.ok.part holds1_6 0 1122 (by decide +kernel)))

theorem holds0_5 : Block.ok 20 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 1850 2109) (Block.part data1_5 0 1419))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1850 2109 (by decide +kernel)) (Block.ok.part holds1_5 0 1419 (by decide +kernel)))

theorem holds0_4 : Block.ok 20 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 2215 1744) (Block.part data1_4 0 1850))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2215 1744 (by decide +kernel)) (Block.ok.part holds1_4 0 1850 (by decide +kernel)))

theorem holds0_3 : Block.ok 20 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 2618 1341) (Block.part data1_3 0 2215))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 2618 1341 (by decide +kernel)) (Block.ok.part holds1_3 0 2215 (by decide +kernel)))

theorem holds0_2 : Block.ok 20 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 3009 950) (Block.part data1_2 0 2618))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3009 950 (by decide +kernel)) (Block.ok.part holds1_2 0 2618 (by decide +kernel)))

theorem holds0_1 : Block.ok 20 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3445 514) (Block.part data1_1 0 3009))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3445 514 (by decide +kernel)) (Block.ok.part holds1_1 0 3009 (by decide +kernel)))
