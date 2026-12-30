module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S016S004.Data

/-! Terminal root 20. The kernel checks every transition on 116,822 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds7_0 : Block.ok 20 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 20 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 20 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_1 : Block.ok 20 data4_1 :=
  Block.pass (b := (Block.part data5_0 1762 1582)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1762 1582 (by decide +kernel))

theorem holds4_0 : Block.ok 20 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 1762)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 1762 (by decide +kernel))

theorem holds3_3 : Block.ok 20 data3_3 :=
  Block.pass (b := (Block.part data4_1 1990 1851)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 1990 1851 (by decide +kernel))

theorem holds3_2 : Block.ok 20 data3_2 :=
  Block.pass (b := (Block.part data4_1 44 1946)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 44 1946 (by decide +kernel))

theorem holds3_1 : Block.ok 20 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 1857 1983) (Block.part data4_1 0 44))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 1857 1983 (by decide +kernel)) (Block.ok.part holds4_1 0 44 (by decide +kernel)))

theorem holds3_0 : Block.ok 20 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1857)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1857 (by decide +kernel))

theorem holds2_4 : Block.ok 20 data2_4 :=
  Block.pass (b := (Block.part data3_3 811 2308)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 811 2308 (by decide +kernel))

theorem holds2_3 : Block.ok 20 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 1454 1664) (Block.part data3_3 0 811))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 1454 1664 (by decide +kernel)) (Block.ok.part holds3_3 0 811 (by decide +kernel)))

theorem holds2_2 : Block.ok 20 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 1762 1357) (Block.part data3_2 0 1454))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 1762 1357 (by decide +kernel)) (Block.ok.part holds3_2 0 1454 (by decide +kernel)))

theorem holds2_1 : Block.ok 20 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2308 810) (Block.part data3_1 0 1762))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2308 810 (by decide +kernel)) (Block.ok.part holds3_1 0 1762 (by decide +kernel)))

theorem holds2_0 : Block.ok 20 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2308)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2308 (by decide +kernel))

theorem holds1_7 : Block.ok 20 data1_7 :=
  Block.pass (b := (Block.part data2_4 1668 2262)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_4 1668 2262 (by decide +kernel))

theorem holds1_6 : Block.ok 20 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_3 2955 974) (Block.part data2_4 0 1668))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 2955 974 (by decide +kernel)) (Block.ok.part holds2_4 0 1668 (by decide +kernel)))

theorem holds1_5 : Block.ok 20 data1_5 :=
  Block.pass (b := (Block.part data2_3 253 2702)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_3 253 2702 (by decide +kernel))

theorem holds1_4 : Block.ok 20 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_2 1518 2411) (Block.part data2_3 0 253))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 1518 2411 (by decide +kernel)) (Block.ok.part holds2_3 0 253 (by decide +kernel)))

theorem holds1_3 : Block.ok 20 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_1 3088 841) (Block.part data2_2 0 1518))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3088 841 (by decide +kernel)) (Block.ok.part holds2_2 0 1518 (by decide +kernel)))

theorem holds1_2 : Block.ok 20 data1_2 :=
  Block.pass (b := (Block.part data2_1 679 2409)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 679 2409 (by decide +kernel))

theorem holds1_1 : Block.ok 20 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 2320 1609) (Block.part data2_1 0 679))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2320 1609 (by decide +kernel)) (Block.ok.part holds2_1 0 679 (by decide +kernel)))

theorem holds1_0 : Block.ok 20 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 2320)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 2320 (by decide +kernel))

theorem holds0_10 : Block.ok 20 data0_10 :=
  Block.pass (b := (Block.part data1_7 1377 2279)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_7 1377 2279 (by decide +kernel))

theorem holds0_9 : Block.ok 20 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_6 2348 1307) (Block.part data1_7 0 1377))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 2348 1307 (by decide +kernel)) (Block.ok.part holds1_7 0 1377 (by decide +kernel)))

theorem holds0_8 : Block.ok 20 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_5 3233 423) (Block.part data1_6 0 2348))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3233 423 (by decide +kernel)) (Block.ok.part holds1_6 0 2348 (by decide +kernel)))

theorem holds0_7 : Block.ok 20 data0_7 :=
  Block.pass (b := (Block.part data1_5 240 2993)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_5 240 2993 (by decide +kernel))

theorem holds0_6 : Block.ok 20 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_4 1266 2389) (Block.part data1_5 0 240))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1266 2389 (by decide +kernel)) (Block.ok.part holds1_5 0 240 (by decide +kernel)))

theorem holds0_5 : Block.ok 20 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_3 2359 1296) (Block.part data1_4 0 1266))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2359 1296 (by decide +kernel)) (Block.ok.part holds1_4 0 1266 (by decide +kernel)))

theorem holds0_4 : Block.ok 20 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_2 3452 204) (Block.part data1_3 0 2359))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3452 204 (by decide +kernel)) (Block.ok.part holds1_3 0 2359 (by decide +kernel)))

theorem holds0_3 : Block.ok 20 data0_3 :=
  Block.pass (b := (Block.part data1_2 592 2860)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_2 592 2860 (by decide +kernel))

theorem holds0_2 : Block.ok 20 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 1490 2165) (Block.part data1_2 0 592))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 1490 2165 (by decide +kernel)) (Block.ok.part holds1_2 0 592 (by decide +kernel)))

theorem holds0_1 : Block.ok 20 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2563 1092) (Block.part data1_1 0 1490))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2563 1092 (by decide +kernel)) (Block.ok.part holds1_1 0 1490 (by decide +kernel)))

theorem holds0_0 : Block.ok 20 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2563)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2563 (by decide +kernel))
