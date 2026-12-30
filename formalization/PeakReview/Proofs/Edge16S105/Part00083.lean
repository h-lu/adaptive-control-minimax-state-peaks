module

public import PeakReview.Proofs.Edge16S105.Part00076

/-! Terminal root 16. The kernel checks every transition on 166,428 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S105
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_14 386 3560) (Block.part data16_15 0 1885))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 386 3560 (by decide +kernel)) (Block.ok.part holds16_15 0 1885 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_12 2779 1167) (Block.add data16_13 (Block.part data16_14 0 386)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 2779 1167 (by decide +kernel)) (Block.ok.add holds16_13 (Block.ok.part holds16_14 0 386 (by decide +kernel))))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_11 1240 2705) (Block.part data16_12 0 2779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 1240 2705 (by decide +kernel)) (Block.ok.part holds16_12 0 2779 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 3717 229) (Block.add data16_10 (Block.part data16_11 0 1240)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 3717 229 (by decide +kernel)) (Block.ok.add holds16_10 (Block.ok.part holds16_11 0 1240 (by decide +kernel))))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 2183 1763) (Block.part data16_9 0 3717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 2183 1763 (by decide +kernel)) (Block.ok.part holds16_9 0 3717 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_7 590 3355) (Block.part data16_8 0 2183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 590 3355 (by decide +kernel)) (Block.ok.part holds16_8 0 2183 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 2814 1132) (Block.add data16_6 (Block.part data16_7 0 590)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 2814 1132 (by decide +kernel)) (Block.ok.add holds16_6 (Block.ok.part holds16_7 0 590 (by decide +kernel))))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 1183 2763) (Block.part data16_5 0 2814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1183 2763 (by decide +kernel)) (Block.ok.part holds16_5 0 2814 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 3369 577) (Block.add data16_3 (Block.part data16_4 0 1183)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 3369 577 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 1183 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1735 2211) (Block.part data16_2 0 3369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1735 2211 (by decide +kernel)) (Block.ok.part holds16_2 0 3369 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1735))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1735 (by decide +kernel)))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_15 3411 462) data15_16)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 3411 462 (by decide +kernel)) holds15_16)

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_14 2707 1166) (Block.part data15_15 0 3411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 2707 1166 (by decide +kernel)) (Block.ok.part holds15_15 0 3411 (by decide +kernel)))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_13 1984 1889) (Block.part data15_14 0 2707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 1984 1889 (by decide +kernel)) (Block.ok.part holds15_14 0 2707 (by decide +kernel)))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_12 1051 2822) (Block.part data15_13 0 1984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 1051 2822 (by decide +kernel)) (Block.ok.part holds15_13 0 1984 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_10 3811 62) (Block.add data15_11 (Block.part data15_12 0 1051)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 3811 62 (by decide +kernel)) (Block.ok.add holds15_11 (Block.ok.part holds15_12 0 1051 (by decide +kernel))))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_9 2608 1265) (Block.part data15_10 0 3811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 2608 1265 (by decide +kernel)) (Block.ok.part holds15_10 0 3811 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_8 1283 2590) (Block.part data15_9 0 2608))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 1283 2590 (by decide +kernel)) (Block.ok.part holds15_9 0 2608 (by decide +kernel)))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 3777 96) (Block.add data15_7 (Block.part data15_8 0 1283)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 3777 96 (by decide +kernel)) (Block.ok.add holds15_7 (Block.ok.part holds15_8 0 1283 (by decide +kernel))))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 2267 1605) (Block.part data15_6 0 3777))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 2267 1605 (by decide +kernel)) (Block.ok.part holds15_6 0 3777 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_4 722 3151) (Block.part data15_5 0 2267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 722 3151 (by decide +kernel)) (Block.ok.part holds15_5 0 2267 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 3076 797) (Block.add data15_3 (Block.part data15_4 0 722)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 3076 797 (by decide +kernel)) (Block.ok.add holds15_3 (Block.ok.part holds15_4 0 722 (by decide +kernel))))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1629 2244) (Block.part data15_2 0 3076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1629 2244 (by decide +kernel)) (Block.ok.part holds15_2 0 3076 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1629))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1629 (by decide +kernel)))

theorem holds13_11 : Block.ok 16 data13_11 :=
  Block.pass (b := (Block.part data14_12 132 3888)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_12 132 3888 (by decide +kernel))

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_11 145 3875) (Block.part data14_12 0 132))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 145 3875 (by decide +kernel)) (Block.ok.part holds14_12 0 132 (by decide +kernel)))

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_9 4006 13) (Block.add data14_10 (Block.part data14_11 0 145)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 4006 13 (by decide +kernel)) (Block.ok.add holds14_10 (Block.ok.part holds14_11 0 145 (by decide +kernel))))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_8 3720 300) (Block.part data14_9 0 4006))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 3720 300 (by decide +kernel)) (Block.ok.part holds14_9 0 4006 (by decide +kernel)))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_7 3449 571) (Block.part data14_8 0 3720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 3449 571 (by decide +kernel)) (Block.ok.part holds14_8 0 3720 (by decide +kernel)))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_6 3061 958) (Block.part data14_7 0 3449))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 3061 958 (by decide +kernel)) (Block.ok.part holds14_7 0 3449 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_5 2651 1369) (Block.part data14_6 0 3061))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 2651 1369 (by decide +kernel)) (Block.ok.part holds14_6 0 3061 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 2159 1861) (Block.part data14_5 0 2651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 2159 1861 (by decide +kernel)) (Block.ok.part holds14_5 0 2651 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 1649 2370) (Block.part data14_4 0 2159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 1649 2370 (by decide +kernel)) (Block.ok.part holds14_4 0 2159 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 1228 2792) (Block.part data14_3 0 1649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1228 2792 (by decide +kernel)) (Block.ok.part holds14_3 0 1649 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 595 3425) (Block.part data14_2 0 1228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 595 3425 (by decide +kernel)) (Block.ok.part holds14_2 0 1228 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 595 (by decide +kernel)))

theorem holds12_11 : Block.ok 16 data12_11 :=
  Block.pass (b := (Block.part data13_11 198 3830)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_11 198 3830 (by decide +kernel))

theorem holds12_10 : Block.ok 16 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_10 478 3550) (Block.part data13_11 0 198))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 478 3550 (by decide +kernel)) (Block.ok.part holds13_11 0 198 (by decide +kernel)))

theorem holds12_9 : Block.ok 16 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_9 752 3275) (Block.part data13_10 0 478))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 752 3275 (by decide +kernel)) (Block.ok.part holds13_10 0 478 (by decide +kernel)))

theorem holds12_8 : Block.ok 16 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_8 946 3082) (Block.part data13_9 0 752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 946 3082 (by decide +kernel)) (Block.ok.part holds13_9 0 752 (by decide +kernel)))

theorem holds12_7 : Block.ok 16 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_7 1111 2916) (Block.part data13_8 0 946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 1111 2916 (by decide +kernel)) (Block.ok.part holds13_8 0 946 (by decide +kernel)))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_6 1213 2815) (Block.part data13_7 0 1111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 1213 2815 (by decide +kernel)) (Block.ok.part holds13_7 0 1111 (by decide +kernel)))
