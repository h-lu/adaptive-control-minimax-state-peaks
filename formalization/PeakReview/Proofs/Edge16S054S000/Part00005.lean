module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S054S000.Data

/-! Terminal root 16. The kernel checks every transition on 128,837 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S054S000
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

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_0 1255 254)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1255 254 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 623 632)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 623 632 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 623)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 623 (by decide +kernel))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.part data3_2 2183 816)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 2183 816 (by decide +kernel))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.part data3_2 1146 1037)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 1146 1037 (by decide +kernel))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_2 107 1039)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 107 1039 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_1 1706 1292) (Block.part data3_2 0 107))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 1706 1292 (by decide +kernel)) (Block.ok.part holds3_2 0 107 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_1 87 1619)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 87 1619 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 1500 1498) (Block.part data3_1 0 87))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 1500 1498 (by decide +kernel)) (Block.ok.part holds3_1 0 87 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 1500)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 1500 (by decide +kernel))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.part data2_6 2034 1773)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_6 2034 1773 (by decide +kernel))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.part data2_6 220 1814)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_6 220 1814 (by decide +kernel))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_5 2170 1636) (Block.part data2_6 0 220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 2170 1636 (by decide +kernel)) (Block.ok.part holds2_6 0 220 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.part data2_5 138 2032)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_5 138 2032 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_4 1932 1874) (Block.part data2_5 0 138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1932 1874 (by decide +kernel)) (Block.ok.part holds2_5 0 138 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_3 3593 214) (Block.part data2_4 0 1932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 3593 214 (by decide +kernel)) (Block.ok.part holds2_4 0 1932 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.part data2_3 1316 2277)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_3 1316 2277 (by decide +kernel))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_2 2673 1133) (Block.part data2_3 0 1316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2673 1133 (by decide +kernel)) (Block.ok.part holds2_3 0 1316 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.part data2_2 129 2544)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 129 2544 (by decide +kernel))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 1337 2469) (Block.part data2_2 0 129))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 1337 2469 (by decide +kernel)) (Block.ok.part holds2_2 0 129 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 2553 1253) (Block.part data2_1 0 1337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2553 1253 (by decide +kernel)) (Block.ok.part holds2_1 0 1337 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 2553)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 2553 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.part data1_11 104 3613)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_11 104 3613 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_10 139 3577) (Block.part data1_11 0 104))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 139 3577 (by decide +kernel)) (Block.ok.part holds1_11 0 104 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_9 84 3633) (Block.part data1_10 0 139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 84 3633 (by decide +kernel)) (Block.ok.part holds1_10 0 139 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_8 143 3573) (Block.part data1_9 0 84))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 143 3573 (by decide +kernel)) (Block.ok.part holds1_9 0 84 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_7 152 3565) (Block.part data1_8 0 143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 152 3565 (by decide +kernel)) (Block.ok.part holds1_8 0 143 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 116 3600) (Block.part data1_7 0 152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 116 3600 (by decide +kernel)) (Block.ok.part holds1_7 0 152 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 3644 73) (Block.add data1_5 (Block.part data1_6 0 116)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3644 73 (by decide +kernel)) (Block.ok.add holds1_5 (Block.ok.part holds1_6 0 116 (by decide +kernel))))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 3291 425) (Block.part data1_4 0 3644))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3291 425 (by decide +kernel)) (Block.ok.part holds1_4 0 3644 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 3094 623) (Block.part data1_3 0 3291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3094 623 (by decide +kernel)) (Block.ok.part holds1_3 0 3291 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 2789 927) (Block.part data1_2 0 3094))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2789 927 (by decide +kernel)) (Block.ok.part holds1_2 0 3094 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2730 986) (Block.part data1_1 0 2789))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2730 986 (by decide +kernel)) (Block.ok.part holds1_1 0 2789 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2730)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2730 (by decide +kernel))
