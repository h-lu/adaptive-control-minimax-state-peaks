module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S105S001.Data

/-! Terminal root 16. The kernel checks every transition on 84,455 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S105S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := data5_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := data4_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_0 2070 723)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 2070 723 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 1067 1003)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 1067 1003 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 1067)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 1067 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.part data2_2 2278 1189)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 2278 1189 (by decide +kernel))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.part data2_2 1117 1161)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 1117 1161 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_1 3419 47) (Block.part data2_2 0 1117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3419 47 (by decide +kernel)) (Block.ok.part holds2_2 0 1117 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.part data2_1 2244 1175)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 2244 1175 (by decide +kernel))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.part data2_1 896 1348)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 896 1348 (by decide +kernel))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_0 2987 479) (Block.part data2_1 0 896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2987 479 (by decide +kernel)) (Block.ok.part holds2_1 0 896 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 1496 1491)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1496 1491 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 1496)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 1496 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.part data1_7 922 2623)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_7 922 2623 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_6 2141 1403) (Block.part data1_7 0 922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 2141 1403 (by decide +kernel)) (Block.ok.part holds1_7 0 922 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_5 3284 261) (Block.part data1_6 0 2141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3284 261 (by decide +kernel)) (Block.ok.part holds1_6 0 2141 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.part data1_5 702 2582)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_5 702 2582 (by decide +kernel))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_4 1509 2035) (Block.part data1_5 0 702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1509 2035 (by decide +kernel)) (Block.ok.part holds1_5 0 702 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_3 2327 1217) (Block.part data1_4 0 1509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2327 1217 (by decide +kernel)) (Block.ok.part holds1_4 0 1509 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_2 3279 266) (Block.part data1_3 0 2327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3279 266 (by decide +kernel)) (Block.ok.part holds1_3 0 2327 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.part data1_2 694 2585)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_2 694 2585 (by decide +kernel))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 1609 1935) (Block.part data1_2 0 694))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 1609 1935 (by decide +kernel)) (Block.ok.part holds1_2 0 694 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2590 954) (Block.part data1_1 0 1609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2590 954 (by decide +kernel)) (Block.ok.part holds1_1 0 1609 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2590)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2590 (by decide +kernel))
