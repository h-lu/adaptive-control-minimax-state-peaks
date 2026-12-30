module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S031S001.Data

/-! Terminal root 16. The kernel checks every transition on 85,206 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S031S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := data4_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_0 838 314)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 838 314 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 415 423)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 415 423 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 415)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 415 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.part data2_2 2637 932)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 2637 932 (by decide +kernel))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.part data2_2 1453 1184)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 1453 1184 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.part data2_2 481 972)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 481 972 (by decide +kernel))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_1 3208 361) (Block.part data2_2 0 481))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3208 361 (by decide +kernel)) (Block.ok.part holds2_2 0 481 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.part data2_1 1588 1620)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 1588 1620 (by decide +kernel))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_0 3476 92) (Block.part data2_1 0 1588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3476 92 (by decide +kernel)) (Block.ok.part holds2_1 0 1588 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 1733 1743)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1733 1743 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 1733)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 1733 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.part data1_7 1309 2645)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_7 1309 2645 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_6 2623 1330) (Block.part data1_7 0 1309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 2623 1330 (by decide +kernel)) (Block.ok.part holds1_7 0 1309 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_5 3912 42) (Block.part data1_6 0 2623))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3912 42 (by decide +kernel)) (Block.ok.part holds1_6 0 2623 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.part data1_5 1361 2551)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_5 1361 2551 (by decide +kernel))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_4 2907 1046) (Block.part data1_5 0 1361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2907 1046 (by decide +kernel)) (Block.ok.part holds1_5 0 1361 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.part data1_4 603 2304)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_4 603 2304 (by decide +kernel))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 1825 2129) (Block.part data1_4 0 603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 1825 2129 (by decide +kernel)) (Block.ok.part holds1_4 0 603 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 2545 1408) (Block.part data1_3 0 1825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 2545 1408 (by decide +kernel)) (Block.ok.part holds1_3 0 1825 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 3078 876) (Block.part data1_2 0 2545))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3078 876 (by decide +kernel)) (Block.ok.part holds1_2 0 2545 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3564 389) (Block.part data1_1 0 3078))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3564 389 (by decide +kernel)) (Block.ok.part holds1_1 0 3078 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3564)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3564 (by decide +kernel))
