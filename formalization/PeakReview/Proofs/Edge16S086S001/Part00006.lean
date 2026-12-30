module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S086S001.Data

/-! Terminal root 16. The kernel checks every transition on 160,321 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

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

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.part data7_0 2967 419)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 2967 419 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.part data7_0 2725 242)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 2725 242 (by decide +kernel))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.part data7_0 2098 627)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 2098 627 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 1025 1073)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1025 1073 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1025)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1025 (by decide +kernel))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.part data6_4 1258 2174)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_4 1258 2174 (by decide +kernel))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_3 2621 811) (Block.part data6_4 0 1258))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2621 811 (by decide +kernel)) (Block.ok.part holds6_4 0 1258 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.part data6_3 703 1918)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 703 1918 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_2 2340 1091) (Block.part data6_3 0 703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2340 1091 (by decide +kernel)) (Block.ok.part holds6_3 0 703 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.part data6_2 108 2232)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_2 108 2232 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_1 1285 2147) (Block.part data6_2 0 108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1285 2147 (by decide +kernel)) (Block.ok.part holds6_2 0 108 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 2590 841) (Block.part data6_1 0 1285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2590 841 (by decide +kernel)) (Block.ok.part holds6_1 0 1285 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 2590)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 2590 (by decide +kernel))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.part data5_7 1143 2824)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_7 1143 2824 (by decide +kernel))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_6 2519 1448) (Block.part data5_7 0 1143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 2519 1448 (by decide +kernel)) (Block.ok.part holds5_7 0 1143 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_5 3562 405) (Block.part data5_6 0 2519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 3562 405 (by decide +kernel)) (Block.ok.part holds5_6 0 2519 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.part data5_5 466 3096)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_5 466 3096 (by decide +kernel))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_4 1463 2503) (Block.part data5_5 0 466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 1463 2503 (by decide +kernel)) (Block.ok.part holds5_5 0 466 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_3 2544 1423) (Block.part data5_4 0 1463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2544 1423 (by decide +kernel)) (Block.ok.part holds5_4 0 1463 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_2 3555 412) (Block.part data5_3 0 2544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 3555 412 (by decide +kernel)) (Block.ok.part holds5_3 0 2544 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_2 586 2969)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 586 2969 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 1866 2101) (Block.part data5_2 0 586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1866 2101 (by decide +kernel)) (Block.ok.part holds5_2 0 586 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 3085 881) (Block.part data5_1 0 1866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 3085 881 (by decide +kernel)) (Block.ok.part holds5_1 0 1866 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 3085)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 3085 (by decide +kernel))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.part data4_10 393 3346)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_10 393 3346 (by decide +kernel))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_9 936 2802) (Block.part data4_10 0 393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 936 2802 (by decide +kernel)) (Block.ok.part holds4_10 0 393 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_8 1524 2214) (Block.part data4_9 0 936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 1524 2214 (by decide +kernel)) (Block.ok.part holds4_9 0 936 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_7 2076 1662) (Block.part data4_8 0 1524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 2076 1662 (by decide +kernel)) (Block.ok.part holds4_8 0 1524 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_6 2630 1108) (Block.part data4_7 0 2076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 2630 1108 (by decide +kernel)) (Block.ok.part holds4_7 0 2076 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_5 3109 630) (Block.part data4_6 0 2630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 3109 630 (by decide +kernel)) (Block.ok.part holds4_6 0 2630 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_4 3652 86) (Block.part data4_5 0 3109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 3652 86 (by decide +kernel)) (Block.ok.part holds4_5 0 3109 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_4 510 3142)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_4 510 3142 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 965 2773) (Block.part data4_4 0 510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 965 2773 (by decide +kernel)) (Block.ok.part holds4_4 0 510 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 1548 2190) (Block.part data4_3 0 965))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1548 2190 (by decide +kernel)) (Block.ok.part holds4_3 0 965 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 2341 1397) (Block.part data4_2 0 1548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2341 1397 (by decide +kernel)) (Block.ok.part holds4_2 0 1548 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3074 664) (Block.part data4_1 0 2341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3074 664 (by decide +kernel)) (Block.ok.part holds4_1 0 2341 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3074)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3074 (by decide +kernel))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_11 3397 449) data3_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 3397 449 (by decide +kernel)) holds3_12)

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_10 3079 767) (Block.part data3_11 0 3397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 3079 767 (by decide +kernel)) (Block.ok.part holds3_11 0 3397 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_9 2598 1248) (Block.part data3_10 0 3079))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 2598 1248 (by decide +kernel)) (Block.ok.part holds3_10 0 3079 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_8 2140 1706) (Block.part data3_9 0 2598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 2140 1706 (by decide +kernel)) (Block.ok.part holds3_9 0 2598 (by decide +kernel)))
