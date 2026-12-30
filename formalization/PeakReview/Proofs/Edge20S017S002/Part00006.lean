module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S017S002.Data

/-! Terminal root 20. The kernel checks every transition on 160,602 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S017S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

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
  Block.pass (b := (Block.part data6_0 851 748)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 851 748 (by decide +kernel))

theorem holds5_0 : Block.ok 20 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 851)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 851 (by decide +kernel))

theorem holds4_3 : Block.ok 20 data4_3 :=
  Block.pass (b := (Block.part data5_1 2267 1036)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 2267 1036 (by decide +kernel))

theorem holds4_2 : Block.ok 20 data4_2 :=
  Block.pass (b := (Block.part data5_1 722 1545)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 722 1545 (by decide +kernel))

theorem holds4_1 : Block.ok 20 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2109 1194) (Block.part data5_1 0 722))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2109 1194 (by decide +kernel)) (Block.ok.part holds5_1 0 722 (by decide +kernel)))

theorem holds4_0 : Block.ok 20 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2109)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2109 (by decide +kernel))

theorem holds3_4 : Block.ok 20 data3_4 :=
  Block.pass (b := (Block.part data4_3 1925 1240)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 1925 1240 (by decide +kernel))

theorem holds3_3 : Block.ok 20 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 2661 503) (Block.part data4_3 0 1925))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2661 503 (by decide +kernel)) (Block.ok.part holds4_3 0 1925 (by decide +kernel)))

theorem holds3_2 : Block.ok 20 data3_2 :=
  Block.pass (b := (Block.part data4_2 275 2386)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 275 2386 (by decide +kernel))

theorem holds3_1 : Block.ok 20 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 309 2855) (Block.part data4_2 0 275))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 309 2855 (by decide +kernel)) (Block.ok.part holds4_2 0 275 (by decide +kernel)))

theorem holds3_0 : Block.ok 20 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 309))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 309 (by decide +kernel)))

theorem holds2_7 : Block.ok 20 data2_7 :=
  Block.pass (b := (Block.part data3_4 2953 1037)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_4 2953 1037 (by decide +kernel))

theorem holds2_6 : Block.ok 20 data2_6 :=
  Block.pass (b := (Block.part data3_4 1573 1380)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_4 1573 1380 (by decide +kernel))

theorem holds2_5 : Block.ok 20 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_3 3522 468) (Block.part data3_4 0 1573))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 3522 468 (by decide +kernel)) (Block.ok.part holds3_4 0 1573 (by decide +kernel)))

theorem holds2_4 : Block.ok 20 data2_4 :=
  Block.pass (b := (Block.part data3_3 830 2692)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 830 2692 (by decide +kernel))

theorem holds2_3 : Block.ok 20 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 1954 2036) (Block.part data3_3 0 830))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 1954 2036 (by decide +kernel)) (Block.ok.part holds3_3 0 830 (by decide +kernel)))

theorem holds2_2 : Block.ok 20 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 3272 718) (Block.part data3_2 0 1954))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 3272 718 (by decide +kernel)) (Block.ok.part holds3_2 0 1954 (by decide +kernel)))

theorem holds2_1 : Block.ok 20 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 3817 172) (Block.part data3_1 0 3272))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3817 172 (by decide +kernel)) (Block.ok.part holds3_1 0 3272 (by decide +kernel)))

theorem holds2_0 : Block.ok 20 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 3817)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 3817 (by decide +kernel))

theorem holds1_10 : Block.ok 20 data1_10 :=
  Block.pass (b := (Block.part data2_7 2740 1156)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_7 2740 1156 (by decide +kernel))

theorem holds1_9 : Block.ok 20 data1_9 :=
  Block.pass (b := (Block.part data2_7 616 2124)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_7 616 2124 (by decide +kernel))

theorem holds1_8 : Block.ok 20 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_6 1835 2061) (Block.part data2_7 0 616))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1835 2061 (by decide +kernel)) (Block.ok.part holds2_7 0 616 (by decide +kernel)))

theorem holds1_7 : Block.ok 20 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_5 3454 441) (Block.part data2_6 0 1835))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 3454 441 (by decide +kernel)) (Block.ok.part holds2_6 0 1835 (by decide +kernel)))

theorem holds1_6 : Block.ok 20 data1_6 :=
  Block.pass (b := (Block.part data2_5 716 2738)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_5 716 2738 (by decide +kernel))

theorem holds1_5 : Block.ok 20 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 1791 2105) (Block.part data2_5 0 716))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1791 2105 (by decide +kernel)) (Block.ok.part holds2_5 0 716 (by decide +kernel)))

theorem holds1_4 : Block.ok 20 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 2351 1545) (Block.part data2_4 0 1791))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 2351 1545 (by decide +kernel)) (Block.ok.part holds2_4 0 1791 (by decide +kernel)))

theorem holds1_3 : Block.ok 20 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 3002 893) (Block.part data2_3 0 2351))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 3002 893 (by decide +kernel)) (Block.ok.part holds2_3 0 2351 (by decide +kernel)))

theorem holds1_2 : Block.ok 20 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 3576 320) (Block.part data2_2 0 3002))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3576 320 (by decide +kernel)) (Block.ok.part holds2_2 0 3002 (by decide +kernel)))

theorem holds1_1 : Block.ok 20 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3799 96) (Block.part data2_1 0 3576))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3799 96 (by decide +kernel)) (Block.ok.part holds2_1 0 3576 (by decide +kernel)))

theorem holds1_0 : Block.ok 20 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3799)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3799 (by decide +kernel))

theorem holds0_11 : Block.ok 20 data0_11 :=
  Block.pass (b := (Block.part data1_10 1321 2403)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_10 1321 2403 (by decide +kernel))

theorem holds0_10 : Block.ok 20 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_9 2417 1307) (Block.part data1_10 0 1321))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 2417 1307 (by decide +kernel)) (Block.ok.part holds1_10 0 1321 (by decide +kernel)))

theorem holds0_9 : Block.ok 20 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_8 2960 764) (Block.part data1_9 0 2417))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 2960 764 (by decide +kernel)) (Block.ok.part holds1_9 0 2417 (by decide +kernel)))

theorem holds0_8 : Block.ok 20 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_7 3450 274) (Block.part data1_8 0 2960))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 3450 274 (by decide +kernel)) (Block.ok.part holds1_8 0 2960 (by decide +kernel)))

theorem holds0_7 : Block.ok 20 data0_7 :=
  Block.pass (b := (Block.part data1_7 447 3003)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_7 447 3003 (by decide +kernel))

theorem holds0_6 : Block.ok 20 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 773 2951) (Block.part data1_7 0 447))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 773 2951 (by decide +kernel)) (Block.ok.part holds1_7 0 447 (by decide +kernel)))

theorem holds0_5 : Block.ok 20 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 622 3102) (Block.part data1_6 0 773))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 622 3102 (by decide +kernel)) (Block.ok.part holds1_6 0 773 (by decide +kernel)))

theorem holds0_4 : Block.ok 20 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 367 3357) (Block.part data1_5 0 622))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 367 3357 (by decide +kernel)) (Block.ok.part holds1_5 0 622 (by decide +kernel)))

theorem holds0_3 : Block.ok 20 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 172 3552) (Block.part data1_4 0 367))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 172 3552 (by decide +kernel)) (Block.ok.part holds1_4 0 367 (by decide +kernel)))

theorem holds0_2 : Block.ok 20 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 61 3663) (Block.part data1_3 0 172))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 61 3663 (by decide +kernel)) (Block.ok.part holds1_3 0 172 (by decide +kernel)))

theorem holds0_1 : Block.ok 20 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 126 3598) (Block.part data1_2 0 61))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 126 3598 (by decide +kernel)) (Block.ok.part holds1_2 0 61 (by decide +kernel)))

theorem holds0_0 : Block.ok 20 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 126))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 126 (by decide +kernel)))
