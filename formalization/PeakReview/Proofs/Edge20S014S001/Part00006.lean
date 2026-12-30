module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S014S001.Data

/-! Terminal root 20. The kernel checks every transition on 157,973 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := data16_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds16_0

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := data15_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds15_0

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := data14_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds14_0

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.part data11_0 989 1169)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 989 1169 (by decide +kernel))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 989)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 989 (by decide +kernel))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.part data10_1 1121 1318)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1121 1318 (by decide +kernel))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 2041 397) (Block.part data10_1 0 1121))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2041 397 (by decide +kernel)) (Block.ok.part holds10_1 0 1121 (by decide +kernel)))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.part data10_0 906 1135)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 906 1135 (by decide +kernel))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 906)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 906 (by decide +kernel))

theorem holds8_5 : Block.ok 20 data8_5 :=
  Block.pass (b := (Block.part data9_3 856 2210)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 856 2210 (by decide +kernel))

theorem holds8_4 : Block.ok 20 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_2 1346 1719) (Block.part data9_3 0 856))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1346 1719 (by decide +kernel)) (Block.ok.part holds9_3 0 856 (by decide +kernel)))

theorem holds8_3 : Block.ok 20 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_1 2169 896) (Block.part data9_2 0 1346))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2169 896 (by decide +kernel)) (Block.ok.part holds9_2 0 1346 (by decide +kernel)))

theorem holds8_2 : Block.ok 20 data8_2 :=
  Block.pass (b := (Block.part data9_1 113 2056)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 113 2056 (by decide +kernel))

theorem holds8_1 : Block.ok 20 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 1227 1838) (Block.part data9_1 0 113))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 1227 1838 (by decide +kernel)) (Block.ok.part holds9_1 0 113 (by decide +kernel)))

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 1227)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 1227 (by decide +kernel))

theorem holds7_8 : Block.ok 20 data7_8 :=
  Block.pass (b := (Block.part data8_5 486 3236)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_5 486 3236 (by decide +kernel))

theorem holds7_7 : Block.ok 20 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_4 1168 2553) (Block.part data8_5 0 486))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 1168 2553 (by decide +kernel)) (Block.ok.part holds8_5 0 486 (by decide +kernel)))

theorem holds7_6 : Block.ok 20 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_3 2070 1651) (Block.part data8_4 0 1168))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 2070 1651 (by decide +kernel)) (Block.ok.part holds8_4 0 1168 (by decide +kernel)))

theorem holds7_5 : Block.ok 20 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_2 3514 208) (Block.part data8_3 0 2070))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 3514 208 (by decide +kernel)) (Block.ok.part holds8_3 0 2070 (by decide +kernel)))

theorem holds7_4 : Block.ok 20 data7_4 :=
  Block.pass (b := (Block.part data8_2 1234 2280)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 1234 2280 (by decide +kernel))

theorem holds7_3 : Block.ok 20 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_1 2509 1212) (Block.part data8_2 0 1234))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2509 1212 (by decide +kernel)) (Block.ok.part holds8_2 0 1234 (by decide +kernel)))

theorem holds7_2 : Block.ok 20 data7_2 :=
  Block.pass (b := (Block.part data8_1 376 2133)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 376 2133 (by decide +kernel))

theorem holds7_1 : Block.ok 20 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 2168 1553) (Block.part data8_1 0 376))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2168 1553 (by decide +kernel)) (Block.ok.part holds8_1 0 376 (by decide +kernel)))

theorem holds7_0 : Block.ok 20 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 2168)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 2168 (by decide +kernel))

theorem holds6_9 : Block.ok 20 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_7 3564 99) data7_8)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 3564 99 (by decide +kernel)) holds7_8)

theorem holds6_8 : Block.ok 20 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_6 3362 300) (Block.part data7_7 0 3564))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 3362 300 (by decide +kernel)) (Block.ok.part holds7_7 0 3564 (by decide +kernel)))

theorem holds6_7 : Block.ok 20 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_5 3278 385) (Block.part data7_6 0 3362))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3278 385 (by decide +kernel)) (Block.ok.part holds7_6 0 3362 (by decide +kernel)))

theorem holds6_6 : Block.ok 20 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_4 3500 163) (Block.part data7_5 0 3278))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 3500 163 (by decide +kernel)) (Block.ok.part holds7_5 0 3278 (by decide +kernel)))

theorem holds6_5 : Block.ok 20 data6_5 :=
  Block.pass (b := (Block.part data7_4 213 3287)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_4 213 3287 (by decide +kernel))

theorem holds6_4 : Block.ok 20 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 503 3159) (Block.part data7_4 0 213))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 503 3159 (by decide +kernel)) (Block.ok.part holds7_4 0 213 (by decide +kernel)))

theorem holds6_3 : Block.ok 20 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 1090 2573) (Block.part data7_3 0 503))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 1090 2573 (by decide +kernel)) (Block.ok.part holds7_3 0 503 (by decide +kernel)))

theorem holds6_2 : Block.ok 20 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 2051 1612) (Block.part data7_2 0 1090))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2051 1612 (by decide +kernel)) (Block.ok.part holds7_2 0 1090 (by decide +kernel)))

theorem holds6_1 : Block.ok 20 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 2840 822) (Block.part data7_1 0 2051))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2840 822 (by decide +kernel)) (Block.ok.part holds7_1 0 2051 (by decide +kernel)))

theorem holds6_0 : Block.ok 20 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 2840)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 2840 (by decide +kernel))

theorem holds5_10 : Block.ok 20 data5_10 :=
  Block.pass (b := (Block.part data6_9 316 3531)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_9 316 3531 (by decide +kernel))

theorem holds5_9 : Block.ok 20 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_8 197 3650) (Block.part data6_9 0 316))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 197 3650 (by decide +kernel)) (Block.ok.part holds6_9 0 316 (by decide +kernel)))

theorem holds5_8 : Block.ok 20 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_7 43 3804) (Block.part data6_8 0 197))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 43 3804 (by decide +kernel)) (Block.ok.part holds6_8 0 197 (by decide +kernel)))

theorem holds5_7 : Block.ok 20 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_6 117 3730) (Block.part data6_7 0 43))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 117 3730 (by decide +kernel)) (Block.ok.part holds6_7 0 43 (by decide +kernel)))

theorem holds5_6 : Block.ok 20 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_5 376 3470) (Block.part data6_6 0 117))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 376 3470 (by decide +kernel)) (Block.ok.part holds6_6 0 117 (by decide +kernel)))

theorem holds5_5 : Block.ok 20 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_4 558 3289) (Block.part data6_5 0 376))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 558 3289 (by decide +kernel)) (Block.ok.part holds6_5 0 376 (by decide +kernel)))

theorem holds5_4 : Block.ok 20 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_3 800 3047) (Block.part data6_4 0 558))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 800 3047 (by decide +kernel)) (Block.ok.part holds6_4 0 558 (by decide +kernel)))

theorem holds5_3 : Block.ok 20 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_2 1469 2378) (Block.part data6_3 0 800))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1469 2378 (by decide +kernel)) (Block.ok.part holds6_3 0 800 (by decide +kernel)))

theorem holds5_2 : Block.ok 20 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_1 2492 1355) (Block.part data6_2 0 1469))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 2492 1355 (by decide +kernel)) (Block.ok.part holds6_2 0 1469 (by decide +kernel)))

theorem holds5_1 : Block.ok 20 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 3210 636) (Block.part data6_1 0 2492))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 3210 636 (by decide +kernel)) (Block.ok.part holds6_1 0 2492 (by decide +kernel)))

theorem holds5_0 : Block.ok 20 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 3210)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 3210 (by decide +kernel))
