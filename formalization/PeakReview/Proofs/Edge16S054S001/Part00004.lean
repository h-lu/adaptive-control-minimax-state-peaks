module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S054S001.Data

/-! Terminal root 16. The kernel checks every transition on 101,484 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S054S001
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

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.part data3_0 2016 571)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 2016 571 (by decide +kernel))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_0 1445 571)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 1445 571 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 712 733)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 712 733 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 712)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 712 (by decide +kernel))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.part data2_3 2605 1270)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_3 2605 1270 (by decide +kernel))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.part data2_3 1194 1411)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_3 1194 1411 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_2 3773 101) (Block.part data2_3 0 1194))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 3773 101 (by decide +kernel)) (Block.ok.part holds2_3 0 1194 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.part data2_2 2280 1493)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 2280 1493 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.part data2_2 548 1732)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 548 1732 (by decide +kernel))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_1 2665 1209) (Block.part data2_2 0 548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2665 1209 (by decide +kernel)) (Block.ok.part holds2_2 0 548 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.part data2_1 957 1708)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 957 1708 (by decide +kernel))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_0 3216 658) (Block.part data2_1 0 957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3216 658 (by decide +kernel)) (Block.ok.part holds2_1 0 957 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 1665 1551)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1665 1551 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 1665)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 1665 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.part data1_9 1249 2381)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_9 1249 2381 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_8 2426 1203) (Block.part data1_9 0 1249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 2426 1203 (by decide +kernel)) (Block.ok.part holds1_9 0 1249 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_7 3552 78) (Block.part data1_8 0 2426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 3552 78 (by decide +kernel)) (Block.ok.part holds1_8 0 2426 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.part data1_7 1125 2427)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_7 1125 2427 (by decide +kernel))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_6 2210 1419) (Block.part data1_7 0 1125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 2210 1419 (by decide +kernel)) (Block.ok.part holds1_7 0 1125 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 2841 789) (Block.part data1_6 0 2210))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 2841 789 (by decide +kernel)) (Block.ok.part holds1_6 0 2210 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 3178 451) (Block.part data1_5 0 2841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3178 451 (by decide +kernel)) (Block.ok.part holds1_5 0 2841 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 3392 238) (Block.part data1_4 0 3178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3392 238 (by decide +kernel)) (Block.ok.part holds1_4 0 3178 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 3540 89) (Block.part data1_3 0 3392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3540 89 (by decide +kernel)) (Block.ok.part holds1_3 0 3392 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 3601 29) (Block.part data1_2 0 3540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3601 29 (by decide +kernel)) (Block.ok.part holds1_2 0 3540 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.part data1_1 101 3500)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 101 3500 (by decide +kernel))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 101 (by decide +kernel)))
