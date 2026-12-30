module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S020S005.Data

/-! Terminal root 16. The kernel checks every transition on 157,583 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 1060 1010)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 1060 1010 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1060)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1060 (by decide +kernel))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_1 2819 938)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 2819 938 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.part data7_1 1757 1062)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 1757 1062 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.part data7_1 472 1285)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 472 1285 (by decide +kernel))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_0 3015 742) (Block.part data7_1 0 472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3015 742 (by decide +kernel)) (Block.ok.part holds7_1 0 472 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 1460 1555)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1460 1555 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1460)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1460 (by decide +kernel))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.part data6_5 2824 994)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_5 2824 994 (by decide +kernel))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.part data6_5 1211 1613)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_5 1211 1613 (by decide +kernel))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_4 3109 709) (Block.part data6_5 0 1211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 3109 709 (by decide +kernel)) (Block.ok.part holds6_5 0 1211 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.part data6_4 1276 1833)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_4 1276 1833 (by decide +kernel))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_3 3033 784) (Block.part data6_4 0 1276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 3033 784 (by decide +kernel)) (Block.ok.part holds6_4 0 1276 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.part data6_3 755 2278)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 755 2278 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_2 2217 1601) (Block.part data6_3 0 755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2217 1601 (by decide +kernel)) (Block.ok.part holds6_3 0 755 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_1 3420 398) (Block.part data6_2 0 2217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 3420 398 (by decide +kernel)) (Block.ok.part holds6_2 0 2217 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_1 670 2750)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 670 2750 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 2089 1728) (Block.part data6_1 0 670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2089 1728 (by decide +kernel)) (Block.ok.part holds6_1 0 670 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 2089)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 2089 (by decide +kernel))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.part data5_10 1367 2341)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_10 1367 2341 (by decide +kernel))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_9 2240 1467) (Block.part data5_10 0 1367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 2240 1467 (by decide +kernel)) (Block.ok.part holds5_10 0 1367 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_8 2926 782) (Block.part data5_9 0 2240))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 2926 782 (by decide +kernel)) (Block.ok.part holds5_9 0 2240 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.part data5_8 217 2709)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_8 217 2709 (by decide +kernel))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_7 1328 2379) (Block.part data5_8 0 217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 1328 2379 (by decide +kernel)) (Block.ok.part holds5_8 0 217 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_6 2286 1421) (Block.part data5_7 0 1328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 2286 1421 (by decide +kernel)) (Block.ok.part holds5_7 0 1328 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_5 2995 713) (Block.part data5_6 0 2286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 2995 713 (by decide +kernel)) (Block.ok.part holds5_6 0 2286 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_4 3517 190) (Block.part data5_5 0 2995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 3517 190 (by decide +kernel)) (Block.ok.part holds5_5 0 2995 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.part data5_4 398 3119)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_4 398 3119 (by decide +kernel))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_3 1019 2688) (Block.part data5_4 0 398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1019 2688 (by decide +kernel)) (Block.ok.part holds5_4 0 398 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_2 1603 2105) (Block.part data5_3 0 1019))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1603 2105 (by decide +kernel)) (Block.ok.part holds5_3 0 1019 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 2120 1587) (Block.part data5_2 0 1603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2120 1587 (by decide +kernel)) (Block.ok.part holds5_2 0 1603 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2687 1020) (Block.part data5_1 0 2120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2687 1020 (by decide +kernel)) (Block.ok.part holds5_1 0 2120 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2687)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2687 (by decide +kernel))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.part data4_13 303 3551)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_13 303 3551 (by decide +kernel))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_12 468 3385) (Block.part data4_13 0 303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 468 3385 (by decide +kernel)) (Block.ok.part holds4_13 0 303 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_11 546 3308) (Block.part data4_12 0 468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 546 3308 (by decide +kernel)) (Block.ok.part holds4_12 0 468 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_10 605 3248) (Block.part data4_11 0 546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 605 3248 (by decide +kernel)) (Block.ok.part holds4_11 0 546 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_9 546 3308) (Block.part data4_10 0 605))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 546 3308 (by decide +kernel)) (Block.ok.part holds4_10 0 605 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_8 445 3408) (Block.part data4_9 0 546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 445 3408 (by decide +kernel)) (Block.ok.part holds4_9 0 546 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_7 252 3602) (Block.part data4_8 0 445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 252 3602 (by decide +kernel)) (Block.ok.part holds4_8 0 445 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_6 144 3709) (Block.part data4_7 0 252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 144 3709 (by decide +kernel)) (Block.ok.part holds4_7 0 252 (by decide +kernel)))
