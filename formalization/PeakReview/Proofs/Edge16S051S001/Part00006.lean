module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S051S001.Data

/-! Terminal root 16. The kernel checks every transition on 167,258 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.part data6_0 2732 689)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 2732 689 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_0 1841 891)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 1841 891 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 973 868)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 973 868 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 973)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 973 (by decide +kernel))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.part data5_3 2590 1248)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_3 2590 1248 (by decide +kernel))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.part data5_3 1121 1469)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_3 1121 1469 (by decide +kernel))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_2 3543 294) (Block.part data5_3 0 1121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 3543 294 (by decide +kernel)) (Block.ok.part holds5_3 0 1121 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.part data5_2 1975 1568)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 1975 1568 (by decide +kernel))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.part data5_2 461 1514)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 461 1514 (by decide +kernel))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_1 2637 1201) (Block.part data5_2 0 461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2637 1201 (by decide +kernel)) (Block.ok.part holds5_2 0 461 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_1 954 1683)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 954 1683 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_0 3091 746) (Block.part data5_1 0 954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 3091 746 (by decide +kernel)) (Block.ok.part holds5_1 0 954 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 1486 1605)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1486 1605 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 1486)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 1486 (by decide +kernel))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.part data4_9 1378 2612)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_9 1378 2612 (by decide +kernel))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_8 2847 1143) (Block.part data4_9 0 1378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 2847 1143 (by decide +kernel)) (Block.ok.part holds4_9 0 1378 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.part data4_8 379 2468)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_8 379 2468 (by decide +kernel))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_7 1683 2307) (Block.part data4_8 0 379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 1683 2307 (by decide +kernel)) (Block.ok.part holds4_8 0 379 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_6 2880 1109) (Block.part data4_7 0 1683))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 2880 1109 (by decide +kernel)) (Block.ok.part holds4_7 0 1683 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.part data4_6 80 2800)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_6 80 2800 (by decide +kernel))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_5 1200 2790) (Block.part data4_6 0 80))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 1200 2790 (by decide +kernel)) (Block.ok.part holds4_6 0 80 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_4 2471 1519) (Block.part data4_5 0 1200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2471 1519 (by decide +kernel)) (Block.ok.part holds4_5 0 1200 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_3 3713 276) (Block.part data4_4 0 2471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3713 276 (by decide +kernel)) (Block.ok.part holds4_4 0 2471 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_3 970 2743)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 970 2743 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_2 2249 1741) (Block.part data4_3 0 970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2249 1741 (by decide +kernel)) (Block.ok.part holds4_3 0 970 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_1 3597 393) (Block.part data4_2 0 2249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3597 393 (by decide +kernel)) (Block.ok.part holds4_2 0 2249 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_1 969 2628)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 969 2628 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 2381 1608) (Block.part data4_1 0 969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2381 1608 (by decide +kernel)) (Block.ok.part holds4_1 0 969 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 2381)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 2381 (by decide +kernel))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.part data3_14 88 3900)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_14 88 3900 (by decide +kernel))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_13 172 3816) (Block.part data3_14 0 88))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 172 3816 (by decide +kernel)) (Block.ok.part holds3_14 0 88 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_12 173 3814) (Block.part data3_13 0 172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 173 3814 (by decide +kernel)) (Block.ok.part holds3_13 0 172 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_11 165 3823) (Block.part data3_12 0 173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 165 3823 (by decide +kernel)) (Block.ok.part holds3_12 0 173 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_9 3963 25) (Block.add data3_10 (Block.part data3_11 0 165)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 3963 25 (by decide +kernel)) (Block.ok.add holds3_10 (Block.ok.part holds3_11 0 165 (by decide +kernel))))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_8 3781 206) (Block.part data3_9 0 3963))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 3781 206 (by decide +kernel)) (Block.ok.part holds3_9 0 3963 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_7 3672 316) (Block.part data3_8 0 3781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 3672 316 (by decide +kernel)) (Block.ok.part holds3_8 0 3781 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_6 3673 314) (Block.part data3_7 0 3672))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 3673 314 (by decide +kernel)) (Block.ok.part holds3_7 0 3672 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_5 3528 460) (Block.part data3_6 0 3673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 3528 460 (by decide +kernel)) (Block.ok.part holds3_6 0 3673 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 3389 598) (Block.part data3_5 0 3528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3389 598 (by decide +kernel)) (Block.ok.part holds3_5 0 3528 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 3265 723) (Block.part data3_4 0 3389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 3265 723 (by decide +kernel)) (Block.ok.part holds3_4 0 3389 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 3236 751) (Block.part data3_3 0 3265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 3236 751 (by decide +kernel)) (Block.ok.part holds3_3 0 3265 (by decide +kernel)))
