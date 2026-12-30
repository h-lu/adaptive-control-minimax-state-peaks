module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S051S004.Data

/-! Terminal root 16. The kernel checks every transition on 159,618 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_0 995 362)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 995 362 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 470 525)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 470 525 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 470)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 470 (by decide +kernel))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_2 1777 1138)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 1777 1138 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.part data4_2 487 1290)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 487 1290 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_1 1806 1109) (Block.part data4_2 0 487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 1806 1109 (by decide +kernel)) (Block.ok.part holds4_2 0 487 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_1 167 1639)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 167 1639 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 1544 1371) (Block.part data4_1 0 167))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 1544 1371 (by decide +kernel)) (Block.ok.part holds4_1 0 167 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1544)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1544 (by decide +kernel))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.part data3_5 1735 2274)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_5 1735 2274 (by decide +kernel))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_4 3235 774) (Block.part data3_5 0 1735))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3235 774 (by decide +kernel)) (Block.ok.part holds3_5 0 1735 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.part data3_4 951 2284)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_4 951 2284 (by decide +kernel))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_3 2990 1019) (Block.part data3_4 0 951))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 2990 1019 (by decide +kernel)) (Block.ok.part holds3_4 0 951 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.part data3_3 1060 1930)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 1060 1930 (by decide +kernel))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_2 2683 1326) (Block.part data3_3 0 1060))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2683 1326 (by decide +kernel)) (Block.ok.part holds3_3 0 1060 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.part data3_2 153 2530)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 153 2530 (by decide +kernel))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 1485 2524) (Block.part data3_2 0 153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 1485 2524 (by decide +kernel)) (Block.ok.part holds3_2 0 153 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2798 1211) (Block.part data3_1 0 1485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2798 1211 (by decide +kernel)) (Block.ok.part holds3_1 0 1485 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2798)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2798 (by decide +kernel))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.part data2_9 233 3563)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_9 233 3563 (by decide +kernel))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_8 342 3453) (Block.part data2_9 0 233))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 342 3453 (by decide +kernel)) (Block.ok.part holds2_9 0 233 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 693 3103) (Block.part data2_8 0 342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 693 3103 (by decide +kernel)) (Block.ok.part holds2_8 0 342 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 1257 2538) (Block.part data2_7 0 693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1257 2538 (by decide +kernel)) (Block.ok.part holds2_7 0 693 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 1842 1953) (Block.part data2_6 0 1257))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1842 1953 (by decide +kernel)) (Block.ok.part holds2_6 0 1257 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 2310 1486) (Block.part data2_5 0 1842))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 2310 1486 (by decide +kernel)) (Block.ok.part holds2_5 0 1842 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 2738 1057) (Block.part data2_4 0 2310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 2738 1057 (by decide +kernel)) (Block.ok.part holds2_4 0 2310 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 2965 831) (Block.part data2_3 0 2738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2965 831 (by decide +kernel)) (Block.ok.part holds2_3 0 2738 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 3252 543) (Block.part data2_2 0 2965))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3252 543 (by decide +kernel)) (Block.ok.part holds2_2 0 2965 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3566 229) (Block.part data2_1 0 3252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3566 229 (by decide +kernel)) (Block.ok.part holds2_1 0 3252 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3566)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3566 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_9 3961 2) data1_10)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 3961 2 (by decide +kernel)) holds1_10)

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.part data1_9 40 3921)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_9 40 3921 (by decide +kernel))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_8 80 3883) (Block.part data1_9 0 40))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 80 3883 (by decide +kernel)) (Block.ok.part holds1_9 0 40 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_7 136 3827) (Block.part data1_8 0 80))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 136 3827 (by decide +kernel)) (Block.ok.part holds1_8 0 80 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 219 3744) (Block.part data1_7 0 136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 219 3744 (by decide +kernel)) (Block.ok.part holds1_7 0 136 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 347 3617) (Block.part data1_6 0 219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 347 3617 (by decide +kernel)) (Block.ok.part holds1_6 0 219 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 569 3394) (Block.part data1_5 0 347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 569 3394 (by decide +kernel)) (Block.ok.part holds1_5 0 347 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 638 3325) (Block.part data1_4 0 569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 638 3325 (by decide +kernel)) (Block.ok.part holds1_4 0 569 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 552 3411) (Block.part data1_3 0 638))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 552 3411 (by decide +kernel)) (Block.ok.part holds1_3 0 638 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 368 3595) (Block.part data1_2 0 552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 368 3595 (by decide +kernel)) (Block.ok.part holds1_2 0 552 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 368 (by decide +kernel)))
