module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S048S001.Data

/-! Terminal root 16. The kernel checks every transition on 87,853 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S048S001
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
  Block.pass (b := (Block.part data3_0 1626 1134)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 1626 1134 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 779 847)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 779 847 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 779)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 779 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.part data2_2 2050 1610)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 2050 1610 (by decide +kernel))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.part data2_2 368 1682)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 368 1682 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_1 2562 1097) (Block.part data2_2 0 368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2562 1097 (by decide +kernel)) (Block.ok.part holds2_2 0 368 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.part data2_1 1256 1306)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 1256 1306 (by decide +kernel))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.part data2_1 152 1104)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 152 1104 (by decide +kernel))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_0 2602 1057) (Block.part data2_1 0 152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2602 1057 (by decide +kernel)) (Block.ok.part holds2_1 0 152 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 1293 1309)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1293 1309 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 1293)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 1293 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.part data1_7 1021 2529)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_7 1021 2529 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_6 2025 1524) (Block.part data1_7 0 1021))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 2025 1524 (by decide +kernel)) (Block.ok.part holds1_7 0 1021 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_5 3105 444) (Block.part data1_6 0 2025))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3105 444 (by decide +kernel)) (Block.ok.part holds1_6 0 2025 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.part data1_5 714 2391)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_5 714 2391 (by decide +kernel))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_4 1832 1717) (Block.part data1_5 0 714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1832 1717 (by decide +kernel)) (Block.ok.part holds1_5 0 714 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_3 3042 507) (Block.part data1_4 0 1832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3042 507 (by decide +kernel)) (Block.ok.part holds1_4 0 1832 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.part data1_3 704 2338)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_3 704 2338 (by decide +kernel))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_2 1980 1569) (Block.part data1_3 0 704))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1980 1569 (by decide +kernel)) (Block.ok.part holds1_3 0 704 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_1 3299 250) (Block.part data1_2 0 1980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3299 250 (by decide +kernel)) (Block.ok.part holds1_2 0 1980 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.part data1_1 978 2321)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 978 2321 (by decide +kernel))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2304 1245) (Block.part data1_1 0 978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2304 1245 (by decide +kernel)) (Block.ok.part holds1_1 0 978 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2304)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2304 (by decide +kernel))
