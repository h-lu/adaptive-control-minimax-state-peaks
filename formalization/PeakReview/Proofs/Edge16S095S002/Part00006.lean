module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S095S002.Data

/-! Terminal root 16. The kernel checks every transition on 163,270 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S095S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 1156 949)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1156 949 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1156)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1156 (by decide +kernel))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.part data6_1 2452 1509)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 2452 1509 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.part data6_1 1224 1228)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 1224 1228 (by decide +kernel))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.part data6_1 148 1076)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 148 1076 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_0 2998 962) (Block.part data6_1 0 148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2998 962 (by decide +kernel)) (Block.ok.part holds6_1 0 148 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 1488 1510)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 1488 1510 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1488)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1488 (by decide +kernel))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.part data5_5 1047 2816)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_5 1047 2816 (by decide +kernel))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_4 2434 1429) (Block.part data5_5 0 1047))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 2434 1429 (by decide +kernel)) (Block.ok.part holds5_5 0 1047 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.part data5_4 106 2328)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_4 106 2328 (by decide +kernel))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_3 1761 2101) (Block.part data5_4 0 106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1761 2101 (by decide +kernel)) (Block.ok.part holds5_4 0 106 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_2 3545 318) (Block.part data5_3 0 1761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 3545 318 (by decide +kernel)) (Block.ok.part holds5_3 0 1761 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.part data5_2 1528 2017)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 1528 2017 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_1 3241 622) (Block.part data5_2 0 1528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 3241 622 (by decide +kernel)) (Block.ok.part holds5_2 0 1528 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_1 760 2481)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 760 2481 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2122 1740) (Block.part data5_1 0 760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2122 1740 (by decide +kernel)) (Block.ok.part holds5_1 0 760 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2122)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2122 (by decide +kernel))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_8 3841 43) data4_9)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 3841 43 (by decide +kernel)) holds4_9)

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.part data4_8 112 3729)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_8 112 3729 (by decide +kernel))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_7 351 3533) (Block.part data4_8 0 112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 351 3533 (by decide +kernel)) (Block.ok.part holds4_8 0 112 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_6 878 3006) (Block.part data4_7 0 351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 878 3006 (by decide +kernel)) (Block.ok.part holds4_7 0 351 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_5 1500 2384) (Block.part data4_6 0 878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 1500 2384 (by decide +kernel)) (Block.ok.part holds4_6 0 878 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_4 2159 1725) (Block.part data4_5 0 1500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2159 1725 (by decide +kernel)) (Block.ok.part holds4_5 0 1500 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_3 3014 870) (Block.part data4_4 0 2159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3014 870 (by decide +kernel)) (Block.ok.part holds4_4 0 2159 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.part data4_3 276 2738)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 276 2738 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 1128 2756) (Block.part data4_3 0 276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1128 2756 (by decide +kernel)) (Block.ok.part holds4_3 0 276 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 1874 2010) (Block.part data4_2 0 1128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 1874 2010 (by decide +kernel)) (Block.ok.part holds4_2 0 1128 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 2814 1070) (Block.part data4_1 0 1874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2814 1070 (by decide +kernel)) (Block.ok.part holds4_1 0 1874 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 2814)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 2814 (by decide +kernel))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_10 3502 406) data3_11)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 3502 406 (by decide +kernel)) holds3_11)

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_9 3196 712) (Block.part data3_10 0 3502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 3196 712 (by decide +kernel)) (Block.ok.part holds3_10 0 3502 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_8 3080 827) (Block.part data3_9 0 3196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 3080 827 (by decide +kernel)) (Block.ok.part holds3_9 0 3196 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_7 3210 698) (Block.part data3_8 0 3080))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 3210 698 (by decide +kernel)) (Block.ok.part holds3_8 0 3080 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_6 3447 461) (Block.part data3_7 0 3210))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 3447 461 (by decide +kernel)) (Block.ok.part holds3_7 0 3210 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_5 3864 44) (Block.part data3_6 0 3447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 3864 44 (by decide +kernel)) (Block.ok.part holds3_6 0 3447 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.part data3_5 422 3442)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_5 422 3442 (by decide +kernel))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 1119 2788) (Block.part data3_5 0 422))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1119 2788 (by decide +kernel)) (Block.ok.part holds3_5 0 422 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 1592 2316) (Block.part data3_4 0 1119))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1592 2316 (by decide +kernel)) (Block.ok.part holds3_4 0 1119 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 1941 1967) (Block.part data3_3 0 1592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 1941 1967 (by decide +kernel)) (Block.ok.part holds3_3 0 1592 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 2403 1505) (Block.part data3_2 0 1941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 2403 1505 (by decide +kernel)) (Block.ok.part holds3_2 0 1941 (by decide +kernel)))
