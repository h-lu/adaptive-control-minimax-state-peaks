module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S086S003.Data

/-! Terminal root 16. The kernel checks every transition on 159,034 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086S003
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

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.part data7_0 2794 686)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 2794 686 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.part data7_0 2080 714)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 2080 714 (by decide +kernel))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.part data7_0 1484 596)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1484 596 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 1030 454)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1030 454 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1030)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1030 (by decide +kernel))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.part data6_4 1805 1503)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_4 1805 1503 (by decide +kernel))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.part data6_4 241 1564)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_4 241 1564 (by decide +kernel))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_3 1916 1392) (Block.part data6_4 0 241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 1916 1392 (by decide +kernel)) (Block.ok.part holds6_4 0 241 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.part data6_3 315 1601)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 315 1601 (by decide +kernel))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_2 2172 1136) (Block.part data6_3 0 315))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2172 1136 (by decide +kernel)) (Block.ok.part holds6_3 0 315 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.part data6_2 598 1574)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_2 598 1574 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_1 2444 864) (Block.part data6_2 0 598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 2444 864 (by decide +kernel)) (Block.ok.part holds6_2 0 598 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.part data6_1 1078 1366)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 1078 1366 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_0 3077 231) (Block.part data6_1 0 1078))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 3077 231 (by decide +kernel)) (Block.ok.part holds6_1 0 1078 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 1575 1502)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 1575 1502 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1575)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1575 (by decide +kernel))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.part data5_10 728 3025)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_10 728 3025 (by decide +kernel))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_9 1408 2344) (Block.part data5_10 0 728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 1408 2344 (by decide +kernel)) (Block.ok.part holds5_10 0 728 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_8 2014 1738) (Block.part data5_9 0 1408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 2014 1738 (by decide +kernel)) (Block.ok.part holds5_9 0 1408 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_7 2520 1233) (Block.part data5_8 0 2014))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 2520 1233 (by decide +kernel)) (Block.ok.part holds5_8 0 2014 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_6 2974 778) (Block.part data5_7 0 2520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 2974 778 (by decide +kernel)) (Block.ok.part holds5_7 0 2520 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_5 3560 192) (Block.part data5_6 0 2974))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 3560 192 (by decide +kernel)) (Block.ok.part holds5_6 0 2974 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.part data5_5 601 2959)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_5 601 2959 (by decide +kernel))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_4 1473 2279) (Block.part data5_5 0 601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 1473 2279 (by decide +kernel)) (Block.ok.part holds5_5 0 601 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_3 2443 1310) (Block.part data5_4 0 1473))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2443 1310 (by decide +kernel)) (Block.ok.part holds5_4 0 1473 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_2 3455 297) (Block.part data5_3 0 2443))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 3455 297 (by decide +kernel)) (Block.ok.part holds5_3 0 2443 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_2 758 2697)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 758 2697 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 1712 2040) (Block.part data5_2 0 758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1712 2040 (by decide +kernel)) (Block.ok.part holds5_2 0 758 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2863 889) (Block.part data5_1 0 1712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2863 889 (by decide +kernel)) (Block.ok.part holds5_1 0 1712 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2863)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2863 (by decide +kernel))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.part data4_13 75 3691)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_13 75 3691 (by decide +kernel))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_12 57 3709) (Block.part data4_13 0 75))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 57 3709 (by decide +kernel)) (Block.ok.part holds4_13 0 75 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_11 25 3740) (Block.part data4_12 0 57))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 25 3740 (by decide +kernel)) (Block.ok.part holds4_12 0 57 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_9 3661 105) (Block.add data4_10 (Block.part data4_11 0 25)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 3661 105 (by decide +kernel)) (Block.ok.add holds4_10 (Block.ok.part holds4_11 0 25 (by decide +kernel))))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_8 3570 195) (Block.part data4_9 0 3661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 3570 195 (by decide +kernel)) (Block.ok.part holds4_9 0 3661 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_7 3465 301) (Block.part data4_8 0 3570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 3465 301 (by decide +kernel)) (Block.ok.part holds4_8 0 3570 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_6 3407 359) (Block.part data4_7 0 3465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 3407 359 (by decide +kernel)) (Block.ok.part holds4_7 0 3465 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_5 3351 414) (Block.part data4_6 0 3407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 3351 414 (by decide +kernel)) (Block.ok.part holds4_6 0 3407 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_4 3265 501) (Block.part data4_5 0 3351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 3265 501 (by decide +kernel)) (Block.ok.part holds4_5 0 3351 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 3242 524) (Block.part data4_4 0 3265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3242 524 (by decide +kernel)) (Block.ok.part holds4_4 0 3265 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 3436 329) (Block.part data4_3 0 3242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 3436 329 (by decide +kernel)) (Block.ok.part holds4_3 0 3242 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 3501 265) (Block.part data4_2 0 3436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3501 265 (by decide +kernel)) (Block.ok.part holds4_2 0 3436 (by decide +kernel)))
