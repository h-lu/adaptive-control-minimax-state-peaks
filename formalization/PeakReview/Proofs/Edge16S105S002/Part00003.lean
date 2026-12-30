module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S105S002.Data

/-! Terminal root 16. The kernel checks every transition on 73,272 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S105S002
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

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 815 909)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 815 909 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 815)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 815 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.part data2_1 2284 1647)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 2284 1647 (by decide +kernel))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.part data2_1 609 1675)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 609 1675 (by decide +kernel))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_0 2949 981) (Block.part data2_1 0 609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2949 981 (by decide +kernel)) (Block.ok.part holds2_1 0 609 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.part data2_0 1829 1120)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1829 1120 (by decide +kernel))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 1050 779)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1050 779 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 1050)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 1050 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.part data1_5 1774 1751)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_5 1774 1751 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_4 3512 13) (Block.part data1_5 0 1774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3512 13 (by decide +kernel)) (Block.ok.part holds1_5 0 1774 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.part data1_4 1524 1988)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_4 1524 1988 (by decide +kernel))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_3 3316 208) (Block.part data1_4 0 1524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3316 208 (by decide +kernel)) (Block.ok.part holds1_4 0 1524 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.part data1_3 1432 1884)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_3 1432 1884 (by decide +kernel))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_2 3040 485) (Block.part data1_3 0 1432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3040 485 (by decide +kernel)) (Block.ok.part holds1_3 0 1432 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.part data1_2 1073 1967)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_2 1073 1967 (by decide +kernel))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_1 2722 803) (Block.part data1_2 0 1073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2722 803 (by decide +kernel)) (Block.ok.part holds1_2 0 1073 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.part data1_1 792 1930)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 792 1930 (by decide +kernel))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2348 1176) (Block.part data1_1 0 792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2348 1176 (by decide +kernel)) (Block.ok.part holds1_1 0 792 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2348)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2348 (by decide +kernel))
