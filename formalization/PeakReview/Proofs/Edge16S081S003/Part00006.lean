module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S081S003.Data

/-! Terminal root 16. The kernel checks every transition on 161,368 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081S003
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

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 709 910)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 709 910 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 709)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 709 (by decide +kernel))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_1 2549 1304)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 2549 1304 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.part data4_1 1150 1399)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 1150 1399 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_0 3723 130) (Block.part data4_1 0 1150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3723 130 (by decide +kernel)) (Block.ok.part holds4_1 0 1150 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_0 2547 1176)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 2547 1176 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 1232 1315)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1232 1315 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1232)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1232 (by decide +kernel))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.part data3_5 1555 2103)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_5 1555 2103 (by decide +kernel))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_4 3255 402) (Block.part data3_5 0 1555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3255 402 (by decide +kernel)) (Block.ok.part holds3_5 0 1555 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.part data3_4 1201 2054)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_4 1201 2054 (by decide +kernel))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_3 2885 772) (Block.part data3_4 0 1201))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 2885 772 (by decide +kernel)) (Block.ok.part holds3_4 0 1201 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.part data3_3 899 1986)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 899 1986 (by decide +kernel))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_2 2607 1051) (Block.part data3_3 0 899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2607 1051 (by decide +kernel)) (Block.ok.part holds3_3 0 899 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_2 592 2015)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 592 2015 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_1 2311 1346) (Block.part data3_2 0 592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 2311 1346 (by decide +kernel)) (Block.ok.part holds3_2 0 592 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_1 299 2012)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 299 2012 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 1908 1749) (Block.part data3_1 0 299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 1908 1749 (by decide +kernel)) (Block.ok.part holds3_1 0 299 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 1908)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 1908 (by decide +kernel))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.part data2_10 317 3405)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_10 317 3405 (by decide +kernel))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_9 630 3092) (Block.part data2_10 0 317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 630 3092 (by decide +kernel)) (Block.ok.part holds2_10 0 317 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_8 828 2894) (Block.part data2_9 0 630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 828 2894 (by decide +kernel)) (Block.ok.part holds2_9 0 630 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 1066 2655) (Block.part data2_8 0 828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 1066 2655 (by decide +kernel)) (Block.ok.part holds2_8 0 828 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 1280 2442) (Block.part data2_7 0 1066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1280 2442 (by decide +kernel)) (Block.ok.part holds2_7 0 1066 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 1758 1964) (Block.part data2_6 0 1280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1758 1964 (by decide +kernel)) (Block.ok.part holds2_6 0 1280 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 2215 1507) (Block.part data2_5 0 1758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 2215 1507 (by decide +kernel)) (Block.ok.part holds2_5 0 1758 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 2745 976) (Block.part data2_4 0 2215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 2745 976 (by decide +kernel)) (Block.ok.part holds2_4 0 2215 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 3028 694) (Block.part data2_3 0 2745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 3028 694 (by decide +kernel)) (Block.ok.part holds2_3 0 2745 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 3248 474) (Block.part data2_2 0 3028))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3248 474 (by decide +kernel)) (Block.ok.part holds2_2 0 3028 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3377 344) (Block.part data2_1 0 3248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3377 344 (by decide +kernel)) (Block.ok.part holds2_1 0 3248 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3377)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3377 (by decide +kernel))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.part data1_11 343 3649)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_11 343 3649 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_10 559 3432) (Block.part data1_11 0 343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 559 3432 (by decide +kernel)) (Block.ok.part holds1_11 0 343 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_9 697 3294) (Block.part data1_10 0 559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 697 3294 (by decide +kernel)) (Block.ok.part holds1_10 0 559 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_8 878 3113) (Block.part data1_9 0 697))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 878 3113 (by decide +kernel)) (Block.ok.part holds1_9 0 697 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_7 979 3012) (Block.part data1_8 0 878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 979 3012 (by decide +kernel)) (Block.ok.part holds1_8 0 878 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_6 1292 2699) (Block.part data1_7 0 979))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1292 2699 (by decide +kernel)) (Block.ok.part holds1_7 0 979 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 1595 2396) (Block.part data1_6 0 1292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1595 2396 (by decide +kernel)) (Block.ok.part holds1_6 0 1292 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 2093 1898) (Block.part data1_5 0 1595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2093 1898 (by decide +kernel)) (Block.ok.part holds1_5 0 1595 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 2536 1455) (Block.part data1_4 0 2093))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2536 1455 (by decide +kernel)) (Block.ok.part holds1_4 0 2093 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 2893 1098) (Block.part data1_3 0 2536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 2893 1098 (by decide +kernel)) (Block.ok.part holds1_3 0 2536 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 3306 685) (Block.part data1_2 0 2893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3306 685 (by decide +kernel)) (Block.ok.part holds1_2 0 2893 (by decide +kernel)))
