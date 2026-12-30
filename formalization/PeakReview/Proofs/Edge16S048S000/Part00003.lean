module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S048S000.Data

/-! Terminal root 16. The kernel checks every transition on 86,458 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S048S000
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
  Block.pass (b := (Block.part data3_0 1801 1054)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 1801 1054 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 715 1086)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 715 1086 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 715)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 715 (by decide +kernel))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.part data2_2 1952 1612)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 1952 1612 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.part data2_2 356 1596)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 356 1596 (by decide +kernel))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_1 2323 1241) (Block.part data2_2 0 356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2323 1241 (by decide +kernel)) (Block.ok.part holds2_2 0 356 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.part data2_1 734 1589)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 734 1589 (by decide +kernel))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_0 2630 933) (Block.part data2_1 0 734))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2630 933 (by decide +kernel)) (Block.ok.part holds2_1 0 734 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 1156 1474)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1156 1474 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 1156)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 1156 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.part data1_6 1562 2350)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_6 1562 2350 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_5 3194 717) (Block.part data1_6 0 1562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3194 717 (by decide +kernel)) (Block.ok.part holds1_6 0 1562 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.part data1_5 908 2286)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_5 908 2286 (by decide +kernel))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_4 2431 1480) (Block.part data1_5 0 908))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2431 1480 (by decide +kernel)) (Block.ok.part holds1_5 0 908 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.part data1_4 128 2303)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_4 128 2303 (by decide +kernel))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_3 1702 2210) (Block.part data1_4 0 128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 1702 2210 (by decide +kernel)) (Block.ok.part holds1_4 0 128 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_2 3305 606) (Block.part data1_3 0 1702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3305 606 (by decide +kernel)) (Block.ok.part holds1_3 0 1702 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.part data1_2 1050 2255)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_2 1050 2255 (by decide +kernel))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_1 2746 1165) (Block.part data1_2 0 1050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2746 1165 (by decide +kernel)) (Block.ok.part holds1_2 0 1050 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.part data1_1 504 2242)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 504 2242 (by decide +kernel))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2220 1691) (Block.part data1_1 0 504))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2220 1691 (by decide +kernel)) (Block.ok.part holds1_1 0 504 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2220)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2220 (by decide +kernel))
