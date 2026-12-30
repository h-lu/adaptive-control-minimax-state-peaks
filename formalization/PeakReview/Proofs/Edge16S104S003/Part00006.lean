module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S104S003.Data

/-! Terminal root 16. The kernel checks every transition on 162,300 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_0 1991 1112)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1991 1112 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.part data10_0 1292 699)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1292 699 (by decide +kernel))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 765 527)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 765 527 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 765)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 765 (by decide +kernel))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.part data9_3 915 2150)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 915 2150 (by decide +kernel))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_2 1749 1316) (Block.part data9_3 0 915))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1749 1316 (by decide +kernel)) (Block.ok.part holds9_3 0 915 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_1 2713 352) (Block.part data9_2 0 1749))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2713 352 (by decide +kernel)) (Block.ok.part holds9_2 0 1749 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_1 1139 1574)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 1139 1574 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2400 665) (Block.part data9_1 0 1139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2400 665 (by decide +kernel)) (Block.ok.part holds9_1 0 1139 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2400)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2400 (by decide +kernel))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.part data8_5 1307 2633)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_5 1307 2633 (by decide +kernel))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_4 2590 1349) (Block.part data8_5 0 1307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 2590 1349 (by decide +kernel)) (Block.ok.part holds8_5 0 1307 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_3 3628 311) (Block.part data8_4 0 2590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 3628 311 (by decide +kernel)) (Block.ok.part holds8_4 0 2590 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.part data8_3 767 2861)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_3 767 2861 (by decide +kernel))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_2 1971 1969) (Block.part data8_3 0 767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 1971 1969 (by decide +kernel)) (Block.ok.part holds8_3 0 767 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_1 3455 484) (Block.part data8_2 0 1971))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3455 484 (by decide +kernel)) (Block.ok.part holds8_2 0 1971 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_1 1180 2275)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 1180 2275 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 2657 1282) (Block.part data8_1 0 1180))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2657 1282 (by decide +kernel)) (Block.ok.part holds8_1 0 1180 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 2657)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 2657 (by decide +kernel))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.part data7_8 1051 2886)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_8 1051 2886 (by decide +kernel))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_7 2034 1903) (Block.part data7_8 0 1051))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 2034 1903 (by decide +kernel)) (Block.ok.part holds7_8 0 1051 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_6 3164 772) (Block.part data7_7 0 2034))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 3164 772 (by decide +kernel)) (Block.ok.part holds7_7 0 2034 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.part data7_6 350 2814)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_6 350 2814 (by decide +kernel))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_5 1388 2549) (Block.part data7_6 0 350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 1388 2549 (by decide +kernel)) (Block.ok.part holds7_6 0 350 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_4 2500 1437) (Block.part data7_5 0 1388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 2500 1437 (by decide +kernel)) (Block.ok.part holds7_5 0 1388 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_3 3677 259) (Block.part data7_4 0 2500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 3677 259 (by decide +kernel)) (Block.ok.part holds7_4 0 2500 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_3 944 2733)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 944 2733 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_2 2420 1517) (Block.part data7_3 0 944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2420 1517 (by decide +kernel)) (Block.ok.part holds7_3 0 944 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_1 3927 10) (Block.part data7_2 0 2420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 3927 10 (by decide +kernel)) (Block.ok.part holds7_2 0 2420 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.part data7_1 1351 2576)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 1351 2576 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 2761 1175) (Block.part data7_1 0 1351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2761 1175 (by decide +kernel)) (Block.ok.part holds7_1 0 1351 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 2761)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 2761 (by decide +kernel))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.part data6_12 249 3566)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_12 249 3566 (by decide +kernel))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_11 563 3252) (Block.part data6_12 0 249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 563 3252 (by decide +kernel)) (Block.ok.part holds6_12 0 249 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_10 956 2858) (Block.part data6_11 0 563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 956 2858 (by decide +kernel)) (Block.ok.part holds6_11 0 563 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_9 1476 2339) (Block.part data6_10 0 956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 1476 2339 (by decide +kernel)) (Block.ok.part holds6_10 0 956 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_8 2000 1815) (Block.part data6_9 0 1476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 2000 1815 (by decide +kernel)) (Block.ok.part holds6_9 0 1476 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_7 2503 1311) (Block.part data6_8 0 2000))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 2503 1311 (by decide +kernel)) (Block.ok.part holds6_8 0 2000 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_6 2968 847) (Block.part data6_7 0 2503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 2968 847 (by decide +kernel)) (Block.ok.part holds6_7 0 2503 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_5 3373 441) (Block.part data6_6 0 2968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 3373 441 (by decide +kernel)) (Block.ok.part holds6_6 0 2968 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.part data6_5 128 3245)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_5 128 3245 (by decide +kernel))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_4 808 3007) (Block.part data6_5 0 128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 808 3007 (by decide +kernel)) (Block.ok.part holds6_5 0 128 (by decide +kernel)))
