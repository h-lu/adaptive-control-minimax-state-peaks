module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S080S001.Data

/-! Terminal root 16. The kernel checks every transition on 134,287 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S080S001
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

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_0 1270 539)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1270 539 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_0 682 588)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 682 588 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 336 346)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 336 346 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 336)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 336 (by decide +kernel))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.part data3_3 1644 1662)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 1644 1662 (by decide +kernel))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.part data3_3 104 1540)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 104 1540 (by decide +kernel))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_2 1830 1475) (Block.part data3_3 0 104))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 1830 1475 (by decide +kernel)) (Block.ok.part holds3_3 0 104 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.part data3_2 254 1576)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 254 1576 (by decide +kernel))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_1 1974 1332) (Block.part data3_2 0 254))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 1974 1332 (by decide +kernel)) (Block.ok.part holds3_2 0 254 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.part data3_1 338 1636)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 338 1636 (by decide +kernel))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_0 2414 891) (Block.part data3_1 0 338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2414 891 (by decide +kernel)) (Block.ok.part holds3_1 0 338 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 1148 1266)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 1148 1266 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 1148)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 1148 (by decide +kernel))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.part data2_8 526 3178)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_8 526 3178 (by decide +kernel))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_7 1103 2600) (Block.part data2_8 0 526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 1103 2600 (by decide +kernel)) (Block.ok.part holds2_8 0 526 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_6 1638 2065) (Block.part data2_7 0 1103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1638 2065 (by decide +kernel)) (Block.ok.part holds2_7 0 1103 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_5 2179 1524) (Block.part data2_6 0 1638))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 2179 1524 (by decide +kernel)) (Block.ok.part holds2_6 0 1638 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_4 2773 931) (Block.part data2_5 0 2179))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 2773 931 (by decide +kernel)) (Block.ok.part holds2_5 0 2179 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_3 3125 578) (Block.part data2_4 0 2773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 3125 578 (by decide +kernel)) (Block.ok.part holds2_4 0 2773 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_2 3629 74) (Block.part data2_3 0 3125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 3629 74 (by decide +kernel)) (Block.ok.part holds2_3 0 3125 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.part data2_2 532 3097)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 532 3097 (by decide +kernel))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 1377 2326) (Block.part data2_2 0 532))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 1377 2326 (by decide +kernel)) (Block.ok.part holds2_2 0 532 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 2551 1152) (Block.part data2_1 0 1377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2551 1152 (by decide +kernel)) (Block.ok.part holds2_1 0 1377 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 2551)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 2551 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_9 3737 135) data1_10)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 3737 135 (by decide +kernel)) holds1_10)

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_8 3570 302) (Block.part data1_9 0 3737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 3570 302 (by decide +kernel)) (Block.ok.part holds1_9 0 3737 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_7 3547 325) (Block.part data1_8 0 3570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 3547 325 (by decide +kernel)) (Block.ok.part holds1_8 0 3570 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_6 3546 326) (Block.part data1_7 0 3547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 3546 326 (by decide +kernel)) (Block.ok.part holds1_7 0 3547 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 3645 228) (Block.part data1_6 0 3546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3645 228 (by decide +kernel)) (Block.ok.part holds1_6 0 3546 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 3818 54) (Block.part data1_5 0 3645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3818 54 (by decide +kernel)) (Block.ok.part holds1_5 0 3645 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.part data1_4 25 3793)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_4 25 3793 (by decide +kernel))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 3808 64) (Block.add data1_3 (Block.part data1_4 0 25)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3808 64 (by decide +kernel)) (Block.ok.add holds1_3 (Block.ok.part holds1_4 0 25 (by decide +kernel))))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 3724 148) (Block.part data1_2 0 3808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3724 148 (by decide +kernel)) (Block.ok.part holds1_2 0 3808 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3565 307) (Block.part data1_1 0 3724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3565 307 (by decide +kernel)) (Block.ok.part holds1_1 0 3724 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3565)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3565 (by decide +kernel))
