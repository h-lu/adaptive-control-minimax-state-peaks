module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S099S000.Data

/-! Terminal root 16. The kernel checks every transition on 43,888 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S099S000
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

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := data3_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds3_0

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.part data2_0 2575 1255)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 2575 1255 (by decide +kernel))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 1278 1297)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1278 1297 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 1278)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 1278 (by decide +kernel))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.part data1_2 1665 1835)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_2 1665 1835 (by decide +kernel))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.part data1_2 343 1322)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_2 343 1322 (by decide +kernel))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_1 2717 783) (Block.part data1_2 0 343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2717 783 (by decide +kernel)) (Block.ok.part holds1_2 0 343 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.part data1_1 1165 1552)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 1165 1552 (by decide +kernel))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_0 3076 423) (Block.part data1_1 0 1165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3076 423 (by decide +kernel)) (Block.ok.part holds1_1 0 1165 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.part data1_0 1581 1495)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 1581 1495 (by decide +kernel))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 1581)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 1581 (by decide +kernel))
