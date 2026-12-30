module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S016S003.Data

/-! Terminal root 20. The kernel checks every transition on 127,222 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016S003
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
  Block.pass (b := (Block.part data6_0 1429 1027)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 1429 1027 (by decide +kernel))

theorem holds5_0 : Block.ok 20 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1429)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1429 (by decide +kernel))

theorem holds4_2 : Block.ok 20 data4_2 :=
  Block.pass (b := (Block.part data5_1 1497 1644)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 1497 1644 (by decide +kernel))

theorem holds4_1 : Block.ok 20 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2539 601) (Block.part data5_1 0 1497))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2539 601 (by decide +kernel)) (Block.ok.part holds5_1 0 1497 (by decide +kernel)))

theorem holds4_0 : Block.ok 20 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2539)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2539 (by decide +kernel))

theorem holds3_3 : Block.ok 20 data3_3 :=
  Block.pass (b := (Block.part data4_2 1327 2168)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 1327 2168 (by decide +kernel))

theorem holds3_2 : Block.ok 20 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 2211 1284) (Block.part data4_2 0 1327))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2211 1284 (by decide +kernel)) (Block.ok.part holds4_2 0 1327 (by decide +kernel)))

theorem holds3_1 : Block.ok 20 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 2765 729) (Block.part data4_1 0 2211))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2765 729 (by decide +kernel)) (Block.ok.part holds4_1 0 2211 (by decide +kernel)))

theorem holds3_0 : Block.ok 20 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 2765)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 2765 (by decide +kernel))

theorem holds2_4 : Block.ok 20 data2_4 :=
  Block.pass (b := (Block.part data3_3 1146 2430)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 1146 2430 (by decide +kernel))

theorem holds2_3 : Block.ok 20 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 2430 1145) (Block.part data3_3 0 1146))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2430 1145 (by decide +kernel)) (Block.ok.part holds3_3 0 1146 (by decide +kernel)))

theorem holds2_2 : Block.ok 20 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 3535 40) (Block.part data3_2 0 2430))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 3535 40 (by decide +kernel)) (Block.ok.part holds3_2 0 2430 (by decide +kernel)))

theorem holds2_1 : Block.ok 20 data2_1 :=
  Block.pass (b := (Block.part data3_1 89 3446)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 89 3446 (by decide +kernel))

theorem holds2_0 : Block.ok 20 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 89))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 89 (by decide +kernel)))

theorem holds1_7 : Block.ok 20 data1_7 :=
  Block.pass (b := (Block.part data2_4 1417 2540)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_4 1417 2540 (by decide +kernel))

theorem holds1_6 : Block.ok 20 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_3 3091 866) (Block.part data2_4 0 1417))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 3091 866 (by decide +kernel)) (Block.ok.part holds2_4 0 1417 (by decide +kernel)))

theorem holds1_5 : Block.ok 20 data1_5 :=
  Block.pass (b := (Block.part data2_3 1159 1932)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_3 1159 1932 (by decide +kernel))

theorem holds1_4 : Block.ok 20 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_2 3247 709) (Block.part data2_3 0 1159))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 3247 709 (by decide +kernel)) (Block.ok.part holds2_3 0 1159 (by decide +kernel)))

theorem holds1_3 : Block.ok 20 data1_3 :=
  Block.pass (b := (Block.part data2_2 1207 2040)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 1207 2040 (by decide +kernel))

theorem holds1_2 : Block.ok 20 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 2674 1283) (Block.part data2_2 0 1207))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2674 1283 (by decide +kernel)) (Block.ok.part holds2_2 0 1207 (by decide +kernel)))

theorem holds1_1 : Block.ok 20 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3523 433) (Block.part data2_1 0 2674))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3523 433 (by decide +kernel)) (Block.ok.part holds2_1 0 2674 (by decide +kernel)))

theorem holds1_0 : Block.ok 20 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3523)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3523 (by decide +kernel))

theorem holds0_10 : Block.ok 20 data0_10 :=
  Block.pass (b := (Block.part data1_7 1088 2657)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_7 1088 2657 (by decide +kernel))

theorem holds0_9 : Block.ok 20 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_6 2047 1698) (Block.part data1_7 0 1088))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 2047 1698 (by decide +kernel)) (Block.ok.part holds1_7 0 1088 (by decide +kernel)))

theorem holds0_8 : Block.ok 20 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_5 3245 500) (Block.part data1_6 0 2047))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3245 500 (by decide +kernel)) (Block.ok.part holds1_6 0 2047 (by decide +kernel)))

theorem holds0_7 : Block.ok 20 data0_7 :=
  Block.pass (b := (Block.part data1_5 537 2708)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_5 537 2708 (by decide +kernel))

theorem holds0_6 : Block.ok 20 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_4 1880 1865) (Block.part data1_5 0 537))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1880 1865 (by decide +kernel)) (Block.ok.part holds1_5 0 537 (by decide +kernel)))

theorem holds0_5 : Block.ok 20 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_3 3290 455) (Block.part data1_4 0 1880))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3290 455 (by decide +kernel)) (Block.ok.part holds1_4 0 1880 (by decide +kernel)))

theorem holds0_4 : Block.ok 20 data0_4 :=
  Block.pass (b := (Block.part data1_3 840 2450)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_3 840 2450 (by decide +kernel))

theorem holds0_3 : Block.ok 20 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 1938 1807) (Block.part data1_3 0 840))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1938 1807 (by decide +kernel)) (Block.ok.part holds1_3 0 840 (by decide +kernel)))

theorem holds0_2 : Block.ok 20 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 2836 909) (Block.part data1_2 0 1938))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2836 909 (by decide +kernel)) (Block.ok.part holds1_2 0 1938 (by decide +kernel)))

theorem holds0_1 : Block.ok 20 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3338 406) (Block.part data1_1 0 2836))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3338 406 (by decide +kernel)) (Block.ok.part holds1_1 0 2836 (by decide +kernel)))

theorem holds0_0 : Block.ok 20 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3338)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3338 (by decide +kernel))
