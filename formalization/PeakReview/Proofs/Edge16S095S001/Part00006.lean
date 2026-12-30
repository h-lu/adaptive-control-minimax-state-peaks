module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S095S001.Data

/-! Terminal root 16. The kernel checks every transition on 164,194 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S095S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_0 2508 983)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 2508 983 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 1211 1297)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 1211 1297 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1211)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1211 (by decide +kernel))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.part data5_2 2551 1181)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 2551 1181 (by decide +kernel))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.part data5_2 832 1719)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 832 1719 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_1 2256 1476) (Block.part data5_2 0 832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2256 1476 (by decide +kernel)) (Block.ok.part holds5_2 0 832 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_0 3645 86) (Block.part data5_1 0 2256))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 3645 86 (by decide +kernel)) (Block.ok.part holds5_1 0 2256 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 1659 1986)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1659 1986 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 1659)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 1659 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.part data4_5 1127 2545)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_5 1127 2545 (by decide +kernel))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_4 2500 1172) (Block.part data4_5 0 1127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2500 1172 (by decide +kernel)) (Block.ok.part holds4_5 0 1127 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_3 3293 379) (Block.part data4_4 0 2500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3293 379 (by decide +kernel)) (Block.ok.part holds4_4 0 2500 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.part data4_3 49 3244)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 49 3244 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 442 3230) (Block.part data4_3 0 49))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 442 3230 (by decide +kernel)) (Block.ok.part holds4_3 0 49 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 1076 2596) (Block.part data4_2 0 442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 1076 2596 (by decide +kernel)) (Block.ok.part holds4_2 0 442 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 2468 1203) (Block.part data4_1 0 1076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2468 1203 (by decide +kernel)) (Block.ok.part holds4_1 0 1076 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 2468)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 2468 (by decide +kernel))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.part data3_7 721 3124)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_7 721 3124 (by decide +kernel))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_6 1866 1979) (Block.part data3_7 0 721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 1866 1979 (by decide +kernel)) (Block.ok.part holds3_7 0 721 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_5 2959 886) (Block.part data3_6 0 1866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 2959 886 (by decide +kernel)) (Block.ok.part holds3_6 0 1866 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_4 3500 345) (Block.part data3_5 0 2959))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3500 345 (by decide +kernel)) (Block.ok.part holds3_5 0 2959 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_3 3636 209) (Block.part data3_4 0 3500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 3636 209 (by decide +kernel)) (Block.ok.part holds3_4 0 3500 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_3 4 3632)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 4 3632 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 495 3350) (Block.part data3_3 0 4))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 495 3350 (by decide +kernel)) (Block.ok.part holds3_3 0 4 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 1470 2375) (Block.part data3_2 0 495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 1470 2375 (by decide +kernel)) (Block.ok.part holds3_2 0 495 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2659 1185) (Block.part data3_1 0 1470))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2659 1185 (by decide +kernel)) (Block.ok.part holds3_1 0 1470 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2659)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2659 (by decide +kernel))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.part data2_9 778 3228)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_9 778 3228 (by decide +kernel))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_8 1508 2497) (Block.part data2_9 0 778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 1508 2497 (by decide +kernel)) (Block.ok.part holds2_9 0 778 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_7 2407 1598) (Block.part data2_8 0 1508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 2407 1598 (by decide +kernel)) (Block.ok.part holds2_8 0 1508 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_6 3211 795) (Block.part data2_7 0 2407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 3211 795 (by decide +kernel)) (Block.ok.part holds2_7 0 2407 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_5 3591 414) (Block.part data2_6 0 3211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 3591 414 (by decide +kernel)) (Block.ok.part holds2_6 0 3211 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_4 3781 224) (Block.part data2_5 0 3591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 3781 224 (by decide +kernel)) (Block.ok.part holds2_5 0 3591 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.part data2_4 31 3750)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_4 31 3750 (by decide +kernel))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 502 3504) (Block.part data2_4 0 31))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 502 3504 (by decide +kernel)) (Block.ok.part holds2_4 0 31 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 1114 2891) (Block.part data2_3 0 502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 1114 2891 (by decide +kernel)) (Block.ok.part holds2_3 0 502 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 2016 1989) (Block.part data2_2 0 1114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2016 1989 (by decide +kernel)) (Block.ok.part holds2_2 0 1114 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 2993 1012) (Block.part data2_1 0 2016))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2993 1012 (by decide +kernel)) (Block.ok.part holds2_1 0 2016 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 2993)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 2993 (by decide +kernel))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.part data1_11 540 3475)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_11 540 3475 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_10 1045 2970) (Block.part data1_11 0 540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 1045 2970 (by decide +kernel)) (Block.ok.part holds1_11 0 540 (by decide +kernel)))
