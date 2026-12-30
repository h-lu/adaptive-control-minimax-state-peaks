module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S017S000.Data

/-! Terminal root 20. The kernel checks every transition on 155,696 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S017S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 20 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 20 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_1 : Block.ok 20 data5_1 :=
  Block.pass (b := (Block.part data6_0 636 1048)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 636 1048 (by decide +kernel))

theorem holds5_0 : Block.ok 20 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 636)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 636 (by decide +kernel))

theorem holds4_2 : Block.ok 20 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_0 2206 19) data5_1)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2206 19 (by decide +kernel)) holds5_1)

theorem holds4_1 : Block.ok 20 data4_1 :=
  Block.pass (b := (Block.part data5_0 664 1542)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 664 1542 (by decide +kernel))

theorem holds4_0 : Block.ok 20 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 664)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 664 (by decide +kernel))

theorem holds3_4 : Block.ok 20 data3_4 :=
  Block.pass (b := (Block.part data4_2 630 2702)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 630 2702 (by decide +kernel))

theorem holds3_3 : Block.ok 20 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_1 1666 1666) (Block.part data4_2 0 630))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 1666 1666 (by decide +kernel)) (Block.ok.part holds4_2 0 630 (by decide +kernel)))

theorem holds3_2 : Block.ok 20 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_0 3067 265) (Block.part data4_1 0 1666))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3067 265 (by decide +kernel)) (Block.ok.part holds4_1 0 1666 (by decide +kernel)))

theorem holds3_1 : Block.ok 20 data3_1 :=
  Block.pass (b := (Block.part data4_0 1771 1296)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1771 1296 (by decide +kernel))

theorem holds3_0 : Block.ok 20 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1771)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1771 (by decide +kernel))

theorem holds2_7 : Block.ok 20 data2_7 :=
  Block.pass (b := (Block.part data3_4 923 3058)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_4 923 3058 (by decide +kernel))

theorem holds2_6 : Block.ok 20 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_3 1977 2003) (Block.part data3_4 0 923))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1977 2003 (by decide +kernel)) (Block.ok.part holds3_4 0 923 (by decide +kernel)))

theorem holds2_5 : Block.ok 20 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_2 3038 942) (Block.part data3_3 0 1977))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 3038 942 (by decide +kernel)) (Block.ok.part holds3_3 0 1977 (by decide +kernel)))

theorem holds2_4 : Block.ok 20 data2_4 :=
  Block.pass (b := (Block.part data3_2 445 2593)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 445 2593 (by decide +kernel))

theorem holds2_3 : Block.ok 20 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_1 2353 1627) (Block.part data3_2 0 445))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 2353 1627 (by decide +kernel)) (Block.ok.part holds3_2 0 445 (by decide +kernel)))

theorem holds2_2 : Block.ok 20 data2_2 :=
  Block.pass (b := (Block.part data3_1 139 2214)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 139 2214 (by decide +kernel))

theorem holds2_1 : Block.ok 20 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 1552 2428) (Block.part data3_1 0 139))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 1552 2428 (by decide +kernel)) (Block.ok.part holds3_1 0 139 (by decide +kernel)))

theorem holds2_0 : Block.ok 20 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 1552)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 1552 (by decide +kernel))

theorem holds1_10 : Block.ok 20 data1_10 :=
  Block.pass (b := (Block.part data2_7 360 3349)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_7 360 3349 (by decide +kernel))

theorem holds1_9 : Block.ok 20 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_6 661 3047) (Block.part data2_7 0 360))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 661 3047 (by decide +kernel)) (Block.ok.part holds2_7 0 360 (by decide +kernel)))

theorem holds1_8 : Block.ok 20 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_5 1445 2263) (Block.part data2_6 0 661))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1445 2263 (by decide +kernel)) (Block.ok.part holds2_6 0 661 (by decide +kernel)))

theorem holds1_7 : Block.ok 20 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_4 2297 1411) (Block.part data2_5 0 1445))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 2297 1411 (by decide +kernel)) (Block.ok.part holds2_5 0 1445 (by decide +kernel)))

theorem holds1_6 : Block.ok 20 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_3 3236 472) (Block.part data2_4 0 2297))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 3236 472 (by decide +kernel)) (Block.ok.part holds2_4 0 2297 (by decide +kernel)))

theorem holds1_5 : Block.ok 20 data1_5 :=
  Block.pass (b := (Block.part data2_3 890 2346)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_3 890 2346 (by decide +kernel))

theorem holds1_4 : Block.ok 20 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_2 2141 1567) (Block.part data2_3 0 890))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2141 1567 (by decide +kernel)) (Block.ok.part holds2_3 0 890 (by decide +kernel)))

theorem holds1_3 : Block.ok 20 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_1 3134 574) (Block.part data2_2 0 2141))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3134 574 (by decide +kernel)) (Block.ok.part holds2_2 0 2141 (by decide +kernel)))

theorem holds1_2 : Block.ok 20 data1_2 :=
  Block.pass (b := (Block.part data2_1 326 2808)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 326 2808 (by decide +kernel))

theorem holds1_1 : Block.ok 20 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 1661 2047) (Block.part data2_1 0 326))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 1661 2047 (by decide +kernel)) (Block.ok.part holds2_1 0 326 (by decide +kernel)))

theorem holds1_0 : Block.ok 20 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 1661)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 1661 (by decide +kernel))

theorem holds0_11 : Block.ok 20 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_9 3729 66) data1_10)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 3729 66 (by decide +kernel)) holds1_10)

theorem holds0_10 : Block.ok 20 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_8 3728 67) (Block.part data1_9 0 3729))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 3728 67 (by decide +kernel)) (Block.ok.part holds1_9 0 3729 (by decide +kernel)))

theorem holds0_9 : Block.ok 20 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_7 3732 63) (Block.part data1_8 0 3728))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 3732 63 (by decide +kernel)) (Block.ok.part holds1_8 0 3728 (by decide +kernel)))

theorem holds0_8 : Block.ok 20 data0_8 :=
  Block.pass (b := (Block.part data1_7 3 3729)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_7 3 3729 (by decide +kernel))

theorem holds0_7 : Block.ok 20 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_6 296 3499) (Block.part data1_7 0 3))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 296 3499 (by decide +kernel)) (Block.ok.part holds1_7 0 3 (by decide +kernel)))

theorem holds0_6 : Block.ok 20 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 614 3180) (Block.part data1_6 0 296))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 614 3180 (by decide +kernel)) (Block.ok.part holds1_6 0 296 (by decide +kernel)))

theorem holds0_5 : Block.ok 20 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 1117 2678) (Block.part data1_5 0 614))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1117 2678 (by decide +kernel)) (Block.ok.part holds1_5 0 614 (by decide +kernel)))

theorem holds0_4 : Block.ok 20 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 1476 2319) (Block.part data1_4 0 1117))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 1476 2319 (by decide +kernel)) (Block.ok.part holds1_4 0 1117 (by decide +kernel)))

theorem holds0_3 : Block.ok 20 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 1844 1951) (Block.part data1_3 0 1476))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1844 1951 (by decide +kernel)) (Block.ok.part holds1_3 0 1476 (by decide +kernel)))

theorem holds0_2 : Block.ok 20 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 2131 1664) (Block.part data1_2 0 1844))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2131 1664 (by decide +kernel)) (Block.ok.part holds1_2 0 1844 (by decide +kernel)))

theorem holds0_1 : Block.ok 20 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2814 980) (Block.part data1_1 0 2131))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2814 980 (by decide +kernel)) (Block.ok.part holds1_1 0 2131 (by decide +kernel)))

theorem holds0_0 : Block.ok 20 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2814)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2814 (by decide +kernel))
