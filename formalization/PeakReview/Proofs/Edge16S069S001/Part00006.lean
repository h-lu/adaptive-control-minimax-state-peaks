module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S069S001.Data

/-! Terminal root 16. The kernel checks every transition on 160,598 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S069S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 895 857)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 895 857 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 895)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 895 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_1 669 1477)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 669 1477 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 1223 922) (Block.part data6_1 0 669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 1223 922 (by decide +kernel)) (Block.ok.part holds6_1 0 669 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1223)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1223 (by decide +kernel))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.part data5_2 1502 2176)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 1502 2176 (by decide +kernel))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_1 3016 661) (Block.part data5_2 0 1502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 3016 661 (by decide +kernel)) (Block.ok.part holds5_2 0 1502 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_1 1023 1993)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 1023 1993 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_0 2997 680) (Block.part data5_1 0 1023))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2997 680 (by decide +kernel)) (Block.ok.part holds5_1 0 1023 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 1309 1688)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1309 1688 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 1309)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 1309 (by decide +kernel))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.part data4_5 1405 2508)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_5 1405 2508 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_4 2557 1355) (Block.part data4_5 0 1405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2557 1355 (by decide +kernel)) (Block.ok.part holds4_5 0 1405 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_3 3624 288) (Block.part data4_4 0 2557))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3624 288 (by decide +kernel)) (Block.ok.part holds4_4 0 2557 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_3 792 2832)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 792 2832 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_2 2149 1763) (Block.part data4_3 0 792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2149 1763 (by decide +kernel)) (Block.ok.part holds4_3 0 792 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_1 3411 501) (Block.part data4_2 0 2149))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3411 501 (by decide +kernel)) (Block.ok.part holds4_2 0 2149 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_1 931 2480)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 931 2480 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 2424 1488) (Block.part data4_1 0 931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2424 1488 (by decide +kernel)) (Block.ok.part holds4_1 0 931 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 2424)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 2424 (by decide +kernel))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.part data3_8 718 3074)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_8 718 3074 (by decide +kernel))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_7 1714 2078) (Block.part data3_8 0 718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 1714 2078 (by decide +kernel)) (Block.ok.part holds3_8 0 718 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_6 2701 1090) (Block.part data3_7 0 1714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2701 1090 (by decide +kernel)) (Block.ok.part holds3_7 0 1714 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_5 3602 190) (Block.part data3_6 0 2701))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 3602 190 (by decide +kernel)) (Block.ok.part holds3_6 0 2701 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.part data3_5 572 3030)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_5 572 3030 (by decide +kernel))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_4 1362 2429) (Block.part data3_5 0 572))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1362 2429 (by decide +kernel)) (Block.ok.part holds3_5 0 572 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_3 2345 1447) (Block.part data3_4 0 1362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 2345 1447 (by decide +kernel)) (Block.ok.part holds3_4 0 1362 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_2 3341 450) (Block.part data3_3 0 2345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 3341 450 (by decide +kernel)) (Block.ok.part holds3_3 0 2345 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.part data3_2 571 2770)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 571 2770 (by decide +kernel))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 1633 2159) (Block.part data3_2 0 571))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 1633 2159 (by decide +kernel)) (Block.ok.part holds3_2 0 571 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2836 955) (Block.part data3_1 0 1633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2836 955 (by decide +kernel)) (Block.ok.part holds3_1 0 1633 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2836)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2836 (by decide +kernel))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_10 3386 464) data2_11)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 3386 464 (by decide +kernel)) holds2_11)

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_9 3287 563) (Block.part data2_10 0 3386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 3287 563 (by decide +kernel)) (Block.ok.part holds2_10 0 3386 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_8 3351 499) (Block.part data2_9 0 3287))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 3351 499 (by decide +kernel)) (Block.ok.part holds2_9 0 3287 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 3339 511) (Block.part data2_8 0 3351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 3339 511 (by decide +kernel)) (Block.ok.part holds2_8 0 3351 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 3319 531) (Block.part data2_7 0 3339))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 3319 531 (by decide +kernel)) (Block.ok.part holds2_7 0 3339 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 3221 630) (Block.part data2_6 0 3319))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 3221 630 (by decide +kernel)) (Block.ok.part holds2_6 0 3319 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 3260 590) (Block.part data2_5 0 3221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 3260 590 (by decide +kernel)) (Block.ok.part holds2_5 0 3221 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 3263 587) (Block.part data2_4 0 3260))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 3263 587 (by decide +kernel)) (Block.ok.part holds2_4 0 3260 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 3326 524) (Block.part data2_3 0 3263))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 3326 524 (by decide +kernel)) (Block.ok.part holds2_3 0 3263 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 3375 475) (Block.part data2_2 0 3326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3375 475 (by decide +kernel)) (Block.ok.part holds2_2 0 3326 (by decide +kernel)))
