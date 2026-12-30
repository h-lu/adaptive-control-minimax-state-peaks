module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S072S005.Data

/-! Terminal root 16. The kernel checks every transition on 162,063 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := data15_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds15_0

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := data14_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds14_0

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.part data12_0 1662 1118)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 1662 1118 (by decide +kernel))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 1662)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 1662 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_1 714 1639)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 714 1639 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.add data11_0 (Block.part data11_1 0 714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds11_0 (Block.ok.part holds11_1 0 714 (by decide +kernel)))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.part data10_1 1818 1452)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1818 1452 (by decide +kernel))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 2955 314) (Block.part data10_1 0 1818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2955 314 (by decide +kernel)) (Block.ok.part holds10_1 0 1818 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 2955)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 2955 (by decide +kernel))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.part data9_2 1243 1871)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 1243 1871 (by decide +kernel))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 3035 79) (Block.part data9_2 0 1243))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 3035 79 (by decide +kernel)) (Block.ok.part holds9_2 0 1243 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.part data9_1 540 2495)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 540 2495 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 540 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.part data8_3 2347 1585)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_3 2347 1585 (by decide +kernel))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.part data8_3 739 1608)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_3 739 1608 (by decide +kernel))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_2 3056 875) (Block.part data8_3 0 739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 3056 875 (by decide +kernel)) (Block.ok.part holds8_3 0 739 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.part data8_2 1806 1250)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 1806 1250 (by decide +kernel))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.part data8_2 786 1020)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 786 1020 (by decide +kernel))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_1 3721 211) (Block.part data8_2 0 786))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3721 211 (by decide +kernel)) (Block.ok.part holds8_2 0 786 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.part data8_1 2555 1166)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 2555 1166 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_1 1041 1514)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 1041 1514 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 2785 1146) (Block.part data8_1 0 1041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2785 1146 (by decide +kernel)) (Block.ok.part holds8_1 0 1041 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 2785)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 2785 (by decide +kernel))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.part data7_9 1137 2830)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_9 1137 2830 (by decide +kernel))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_8 2600 1367) (Block.part data7_9 0 1137))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2600 1367 (by decide +kernel)) (Block.ok.part holds7_9 0 1137 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.part data7_8 277 2323)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_8 277 2323 (by decide +kernel))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_7 1955 2012) (Block.part data7_8 0 277))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 1955 2012 (by decide +kernel)) (Block.ok.part holds7_8 0 277 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_6 3740 227) (Block.part data7_7 0 1955))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 3740 227 (by decide +kernel)) (Block.ok.part holds7_7 0 1955 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.part data7_6 1629 2111)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_6 1629 2111 (by decide +kernel))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_5 3538 429) (Block.part data7_6 0 1629))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3538 429 (by decide +kernel)) (Block.ok.part holds7_6 0 1629 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.part data7_5 1099 2439)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_5 1099 2439 (by decide +kernel))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_4 2618 1349) (Block.part data7_5 0 1099))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 2618 1349 (by decide +kernel)) (Block.ok.part holds7_5 0 1099 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.part data7_4 371 2247)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_4 371 2247 (by decide +kernel))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_3 2453 1514) (Block.part data7_4 0 371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 2453 1514 (by decide +kernel)) (Block.ok.part holds7_4 0 371 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_3 523 1930)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 523 1930 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_2 2395 1572) (Block.part data7_3 0 523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2395 1572 (by decide +kernel)) (Block.ok.part holds7_3 0 523 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.part data7_2 147 2248)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 147 2248 (by decide +kernel))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 1520 2447) (Block.part data7_2 0 147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1520 2447 (by decide +kernel)) (Block.ok.part holds7_2 0 147 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 2736 1230) (Block.part data7_1 0 1520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2736 1230 (by decide +kernel)) (Block.ok.part holds7_1 0 1520 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 2736)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 2736 (by decide +kernel))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_15 3448 368) data6_16)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 3448 368 (by decide +kernel)) holds6_16)

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_14 3177 640) (Block.part data6_15 0 3448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 3177 640 (by decide +kernel)) (Block.ok.part holds6_15 0 3448 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_13 2846 970) (Block.part data6_14 0 3177))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 2846 970 (by decide +kernel)) (Block.ok.part holds6_14 0 3177 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_12 2838 979) (Block.part data6_13 0 2846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 2838 979 (by decide +kernel)) (Block.ok.part holds6_13 0 2846 (by decide +kernel)))
